import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.TransposeEquivalence
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitGenerates

/-!
# 2-morphisms realising equivalences at the identity of a unit

The 2-morphisms out of a split object are the sums of their components, as soon as the coproducts
exist and composition keeps them. In the fully dualizable part every endomorphism of a unit splits
into copies of the identity and the coproducts exist by transposition, so an equivalence between
the 2-morphisms out of the identity into two endomorphisms is composition with an invertible
2-morphism between them.

## Main results

* `HigherFusion.ArrowSplitting.exists_component`: an arrow with given components.
* `HigherFusion.ArrowSplitting.exists_realisation`: a functor keeping coproducts, realised.
* `HigherFusion.FusEmbedding.exists_iso_of_equivalence`: **the realisation at a unit.**
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

universe v v₁ u₁ v₂ u₂

section Cofans

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A coproduct all of whose summands but one are initial is that summand. -/
theorem nonempty_iso_of_isInitial {κ : Type} {f : κ → C} (c : Cofan f) (hc : IsColimit c) (i : κ)
    (h : ∀ j, j ≠ i → Nonempty (IsInitial (f j))) : Nonempty (c.pt ≅ f i) := by
  classical
  let g : c.pt ⟶ f i := Cofan.IsColimit.desc hc fun j =>
    if hj : j = i then eqToHom (congrArg f hj) else (h j hj).some.to _
  have hg : c.inj i ≫ g = 𝟙 _ := by simp [g]
  refine ⟨⟨g, c.inj i, Cofan.IsColimit.hom_ext hc _ _ fun j => ?_, hg⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [reassoc_of% hg, Category.comp_id]
  · exact (h j hj).some.hom_ext _ _

/-- Functors keeping coproducts agree at a coproduct as soon as they agree at its summands. -/
theorem nonempty_obj_iso_of_cofan {κ : Type} {f : κ → C} (c : Cofan f) (hc : IsColimit c)
    (F G : C ⥤ D) [PreservesColimit (Discrete.functor f) F]
    [PreservesColimit (Discrete.functor f) G]
    (h : ∀ j, Nonempty (F.obj (f j) ≅ G.obj (f j))) : Nonempty (F.obj c.pt ≅ G.obj c.pt) :=
  ⟨(isColimitCofanMkObjOfIsColimit F f (fun j => c.inj j)
      (hc.ofIsoColimit (Cofan.ext (Iso.refl c.pt)))).coconePointsIsoOfNatIso
    (isColimitCofanMkObjOfIsColimit G f (fun j => c.inj j)
      (hc.ofIsoColimit (Cofan.ext (Iso.refl c.pt))))
    (Discrete.natIso fun j => (h j.as).some)⟩

/-- A decomposition is a coproduct. -/
def isColimitOfDecomposition [Preadditive C] {I : Type} {X : I → C} {Z : C}
    (d : Semisimple.Decomposition X Z) : IsColimit (Cofan.mk Z d.ι) :=
  Cofan.IsColimit.mk _ (fun t => ∑ j, d.π j ≫ t.inj j)
    (fun t j => by
      rw [cofan_mk_inj, Preadditive.comp_sum, Finset.sum_eq_single j
        (fun i _ hi => by rw [← Category.assoc, d.ι_π_ne j i (Ne.symm hi), zero_comp])
        (fun h => absurd (Finset.mem_univ j) h), ← Category.assoc, d.ι_π, Category.id_comp])
    (fun t m hm => by
      refine (Category.id_comp m).symm.trans ((congrArg (· ≫ m) d.total.symm).trans
        ((Preadditive.sum_comp _ _ _).trans ?_))
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, ← hm j, cofan_mk_inj])

end Cofans

section Space

variable {m : ℕ} {X : NUpleSimplicialSpace.{v} (m + 2)} (hX : IsCompleteNFoldSegal X)
  {a b c : X.Obj}

/-- Composition with a fixed arrow first is composition with its 1-morphism. -/
theorem nonempty_compLeft_markedHom (k : hoCat (X.homSpace a b)) :
    Nonempty (compLeft hX c k ⋙ markedHom hX a c ≅ markedHom hX b c ⋙
      Bicategory.precomp (markedObj hX c) ((markedHom hX a b).obj k)) :=
  ⟨NatIso.ofComponents (fun p => markedCompIsoApp hX k p) fun {p p'} φ => by
    have h := markedCompIso_natural hX (𝟙 k) φ
    rw [(markedHom hX a b).map_id, Bicategory.id_whiskerRight, Category.id_comp] at h
    exact h⟩

/-- Composition with an arrow first is an adjoint on both sides where its 1-morphism has
adjoints. -/
theorem adjoints_compLeft (k : hoCat (X.homSpace a b))
    {l r : markedObj hX b ⟶ markedObj hX a}
    (adjl : Bicategory.Adjunction l ((markedHom hX a b).obj k))
    (adjr : Bicategory.Adjunction ((markedHom hX a b).obj k) r) :
    (compLeft hX c k).IsLeftAdjoint ∧ (compLeft hX c k).IsRightAdjoint := by
  obtain ⟨i⟩ := nonempty_compLeft_markedHom hX (c := c) k
  have := (precompAdjunction adjl (markedObj hX c)).isLeftAdjoint
  have := (precompAdjunction adjr (markedObj hX c)).isRightAdjoint
  exact adjoints_of_comp i ⟨inferInstance, inferInstance⟩

variable {hX} {o q : X.Obj} {κ : Type} (A : ArrowSplitting hX o q κ)

include A in
/-- **An arrow out of a split object with given components.** -/
theorem ArrowSplitting.exists_component [HasCoproductsOfShape κ (hoCat (X.homSpace q c))]
    (hR : ∀ {a b d : X.Obj} (k : hoCat (X.homSpace b d)), (compRight hX a k).IsLeftAdjoint)
    (hL : ∀ {a b d : X.Obj} (k : hoCat (X.homSpace a b)), (compLeft hX d k).IsLeftAdjoint)
    (y : κ → hoCat (X.homSpace o c)) :
    ∃ ψ, ∀ i, Nonempty ((compFunctor hX o q c).obj (A.s i, ψ) ≅ y i) := by
  let w := fun j => (compFunctor hX q o c).obj (A.p j, y j)
  refine ⟨∐ w, fun i => ?_⟩
  let L := compLeft hX c (A.s i)
  have := hL (d := c) (A.s i)
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hX (a := o) (b := q) (c := o) (d := c)
  let e : ∀ j, L.obj (w j) ≅
      (compFunctor hX o o c).obj ((compFunctor hX o q o).obj (A.s i, A.p j), y j) := fun j =>
    α.app (A.s i, A.p j, y j)
  have hc := isColimitCofanMkObjOfIsColimit L w _ (coproductIsCoproduct w)
  have hi : ∀ j, j ≠ i → Nonempty (IsInitial (L.obj (w j))) := fun j hj => by
    have := hR (a := o) (y j)
    exact ⟨((A.offDiag i j hj.symm).isInitial.isInitialObj (compRight hX o (y j))).ofIso
      (e j).symm⟩
  obtain ⟨d⟩ := nonempty_iso_of_isInitial _ hc i hi
  obtain ⟨lu⟩ := nonempty_compFunctor_leftUnit hX (a := o) (b := c)
  exact ⟨d ≪≫ e i ≪≫ (compRight hX o (y i)).mapIso (A.diag i).some ≪≫ lu.app (y i)⟩

include A in
/-- **A functor keeping coproducts is composition with an arrow**, where the arrows into the
split object are coproducts of its inclusions. -/
theorem ArrowSplitting.exists_realisation [HasCoproductsOfShape κ (hoCat (X.homSpace q c))]
    (hR : ∀ {a b d : X.Obj} (k : hoCat (X.homSpace b d)), (compRight hX a k).IsLeftAdjoint)
    (hL : ∀ {a b d : X.Obj} (k : hoCat (X.homSpace a b)), (compLeft hX d k).IsLeftAdjoint)
    (hgen : ∀ x : hoCat (X.homSpace o q), ∃ (n : ℕ) (idx : Fin n → κ)
      (f : Cofan fun k => A.s (idx k)), Nonempty (IsColimit f) ∧ Nonempty (f.pt ≅ x))
    (F : hoCat (X.homSpace o q) ⥤ hoCat (X.homSpace o c))
    [∀ n : ℕ, PreservesColimitsOfShape (Discrete (Fin n)) F] :
    ∃ ψ, ∀ x, Nonempty ((compFunctor hX o q c).obj (x, ψ) ≅ F.obj x) := by
  obtain ⟨ψ, hψ⟩ := A.exists_component hR hL fun j => F.obj (A.s j)
  refine ⟨ψ, fun x => ?_⟩
  obtain ⟨n, idx, f, ⟨hf⟩, ⟨i⟩⟩ := hgen x
  have := hR (a := o) ψ
  obtain ⟨j⟩ := nonempty_obj_iso_of_cofan f hf (compRight hX o ψ) F fun k => hψ (idx k)
  exact ⟨((compRight hX o ψ).mapIso i).symm ≪≫ j ≪≫ F.mapIso i⟩

/-- By transposition, the 3-morphisms between two endomorphisms of an object are those out of its
identity into a third, when the source has a left adjoint. -/
theorem exists_isEquivalence_idHom {n : ℕ} {Z : NUpleSimplicialSpace.{v} (n + 3)}
    (hZ : IsCompleteNFoldSegal Z) {u : Z.Obj} (t t' : (Z.homSpace u u).Obj)
    {f : markedObj (n := n + 1) hZ u ⟶ markedObj (n := n + 1) hZ u}
    (A : Bicategory.Adjunction f ((arrowHom hZ u u).obj (hoCat.mk t))) :
    ∃ (w : (Z.homSpace u u).Obj)
      (G : hoCat ((Z.homSpace u u).homSpace t t') ⥤
        hoCat ((Z.homSpace u u).homSpace (Z.idHom u) w)), G.IsEquivalence := by
  have hU := isCompleteNFoldSegal_homSpace hZ u u
  let F := arrowHom hZ u u
  obtain ⟨f₀, ⟨i₀⟩⟩ := exists_arrowHom_iso hZ f
  obtain ⟨f₁, p, r, τ, ⟨ia⟩, ⟨ip⟩⟩ := (arrowSpan hZ u u u).exists_point f₀ t
  obtain ⟨f₂, q, w, τ', ⟨ia'⟩, ⟨iq⟩⟩ := (arrowSpan hZ u u u).exists_point f₀ t'
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  have : IsIso (hoCat.homMk (hoCat.mk l).as) := show IsIso (hoCat.homMk l) from
    hl ▸ Iso.isIso_hom _
  let adj := A.ofIsoLeft (i₀ ≪≫ (F.mapIso ia).symm)
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hZ u
  let ψ : F.obj (hoCat.mk p) ≅ F.obj (hoCat.mk t) ≫ F.obj (hoCat.mk (Z.idHom u)) :=
    F.mapIso ip ≪≫ (ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso _ j.symm
  obtain ⟨L, hL⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (F.preimage ((λ_ _).inv ≫ adj.unit ▷ F.obj (hoCat.mk (Z.idHom u)) ≫ (α_ _ _ _).hom ≫
      F.obj (hoCat.mk f₁) ◁ ψ.inv ≫ ((arrowFrame hZ u u u).iso τ).inv))
  have hT := isEquivalence_whiskerFst_unit_arrows hZ τ τ' (hoCat.mk l) adj ψ
    (hoCat.mk L) ((congrArg F.map hL).trans (F.map_preimage _))
  obtain ⟨a, ha⟩ := exists_isIso_homMk hU.1 ip
  obtain ⟨b, hb⟩ := exists_isIso_homMk hU.1 iq.symm
  have hA := isEquivalence_compLeft hU (c := t') a
  have hB := isEquivalence_compRight hU (a := p) b
  exact ⟨w, (compLeft hU t' (hoCat.mk a) ⋙ compRight hU p (hoCat.mk b)) ⋙
    ((arrowSpan hZ u u u).whiskerFst τ τ' (hoCat.mk l) ⋙ compLeft hU w (hoCat.mk L)),
    inferInstance⟩

/-- The arrows into a split object are coproducts of its inclusions. -/
theorem UnitSplitting.exists_cofan {o q : X.Obj}
    (S : UnitSplitting (markedObj hX o) (markedObj hX q)) (T : ArrowSplitting hX o q (Fin S.n))
    (hT : ∀ j, Nonempty ((markedHom hX o q).obj (T.s j) ≅ S.s j)) (x : hoCat (X.homSpace o q)) :
    ∃ (n : ℕ) (idx : Fin n → Fin S.n) (f : Cofan fun k => T.s (idx k)),
      Nonempty (IsColimit f) ∧ Nonempty (f.pt ≅ x) := by
  let G := markedHom hX o q ⋙ S.equiv.functor
  obtain ⟨d⟩ := S.decomp (G.obj x)
  let e := fun k => S.equiv.functor.mapIso (hT (d.idx k)).some
  refine ⟨d.n, d.idx, Cofan.mk x fun k => G.preimage ((e k).hom ≫ d.ι k), ⟨?_⟩, ⟨Iso.refl _⟩⟩
  exact isColimitOfIsColimitCofanMkObj G _ _ (isColimitOfCofanIso _ _ (isColimitOfDecomposition d)
    e (Iso.refl _) fun k => by simp)

/-- **Equivalences between the arrows into two split objects are composition with an invertible
arrow**, on classes. -/
theorem exists_iso_realisation {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 2)}
    (hY : IsCompleteNFoldSegal Y) {o p q : Y.Obj}
    (hR : ∀ {a b d : Y.Obj} (k : hoCat (Y.homSpace b d)), (compRight hY a k).IsLeftAdjoint)
    (hL : ∀ {a b d : Y.Obj} (k : hoCat (Y.homSpace a b)), (compLeft hY d k).IsLeftAdjoint)
    (Sp : UnitSplitting (markedObj hY o) (markedObj hY p))
    (Sq : UnitSplitting (markedObj hY o) (markedObj hY q))
    [HasCoproductsOfShape (Fin Sp.n) (hoCat (Y.homSpace p q))]
    [HasCoproductsOfShape (Fin Sq.n) (hoCat (Y.homSpace q p))]
    (F : hoCat (Y.homSpace o p) ⥤ hoCat (Y.homSpace o q)) [F.IsEquivalence] :
    ∃ ψ : hoCat.mk p ≅ hoCat.mk q, ∀ x,
      hoCat.homMk x.as ≫ ψ.hom = hoCat.homMk (F.obj x).as := by
  obtain ⟨Tp, hTp⟩ := Sp.exists_arrowSplitting
  obtain ⟨Tq, hTq⟩ := Sq.exists_arrowSplitting
  obtain ⟨a, ha⟩ := Tp.exists_realisation hR hL (Sp.exists_cofan Tp hTp) F
  obtain ⟨b, hb⟩ := Tq.exists_realisation hR hL (Sq.exists_cofan Tq hTq) F.inv
  have ha' : ∀ x, hoCat.homMk x.as ≫ hoCat.homMk a.as = hoCat.homMk (F.obj x).as := fun x =>
    (homMk_compFunctor_obj hY x a).symm.trans (homMk_eq_of_iso hY (ha x).some)
  have hb' : ∀ x, hoCat.homMk x.as ≫ hoCat.homMk b.as = hoCat.homMk (F.inv.obj x).as := fun x =>
    (homMk_compFunctor_obj hY x b).symm.trans (homMk_eq_of_iso hY (hb x).some)
  refine ⟨⟨hoCat.homMk a.as, hoCat.homMk b.as,
    Tp.homMk_eq_of_components (fun x => hR x) fun j => ?_,
    Tq.homMk_eq_of_components (fun x => hR x) fun j => ?_⟩, ha'⟩
  · rw [← Category.assoc, ha', hb', Category.comp_id]
    exact homMk_eq_of_iso hY (F.asEquivalence.unitIso.app _).symm
  · rw [← Category.assoc, hb', ha', Category.comp_id]
    exact homMk_eq_of_iso hY (F.asEquivalence.counitIso.app _)

end Space

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)

include hu

/-- The 3-morphisms out of the identity of a unit into a 2-morphism from it have coproducts. -/
theorem hasCoproductsOfShape_idHom (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) (κ : Type)
    [Finite κ] : HasCoproductsOfShape κ (hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace
      ((E.part.obj (1 : ℕ)).idHom u) w)) := by
  have hU := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u
  obtain ⟨S⟩ := E.nonempty_unitSplitting hu w
  have := S.model.isFiniteAbelian.abelian
  have : HasFiniteBiproducts S.model.carrier := Abelian.hasFiniteBiproducts
  exact Adjunction.hasColimitsOfShape_of_equivalence
    (markedHom hU ((E.part.obj (1 : ℕ)).idHom u) w ⋙ S.equiv.functor)

/-- The 3-morphisms between two endomorphisms of a unit have coproducts, by transposition. -/
theorem hasCoproductsOfShape_twoHom (t t' : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) (κ : Type)
    [Finite κ] :
    HasCoproductsOfShape κ (hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace t t')) := by
  obtain ⟨⟨f, ⟨A⟩⟩, -⟩ := adjoints_of_admitsAdjointCells (n := 0 + 1)
    (E.part_complete.2 (1 : ℕ)) (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u u).obj (hoCat.mk t))
  obtain ⟨w, G, hG⟩ := exists_isEquivalence_idHom (n := 0) (E.part_complete.2 (1 : ℕ)) t t' A
  have := E.hasCoproductsOfShape_idHom hu w κ
  exact Adjunction.hasColimitsOfShape_of_equivalence G

omit hu in
/-- Composition with a 2-morphism of the part on either side keeps colimits. -/
theorem adjoints_comp_twoHom {a b d : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    (k : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace a b)) :
    (compRight (n := 0) (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u)
        d k).IsLeftAdjoint ∧
      (compLeft (n := 0) (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u)
        d k).IsLeftAdjoint := by
  have hU := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u
  obtain ⟨⟨l, ⟨al⟩⟩, r, ⟨ar⟩⟩ := adjoints_of_admitsAdjointCells hU
    (admitsAdjointCells_homSpace E.isPart.2.1.2 u u) ((markedHom hU a b).obj k)
  exact ⟨(adjoints_compRight hU k al ar).1, (adjoints_compLeft hU k al ar).1⟩

/-- **Realisation at a unit.** An equivalence between the 2-morphisms out of the identity into two
endomorphisms of a unit is composition with an invertible 2-morphism, on classes. -/
theorem exists_iso_of_equivalence {t t' : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    (F : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t'))
    [F.IsEquivalence] :
    ∃ ψ : hoCat.mk t ≅ hoCat.mk t', ∀ x,
      hoCat.homMk x.as ≫ ψ.hom = hoCat.homMk (F.obj x).as := by
  obtain ⟨Sp⟩ := E.nonempty_unitSplitting hu t
  obtain ⟨Sq⟩ := E.nonempty_unitSplitting hu t'
  have := E.hasCoproductsOfShape_twoHom hu t t' (Fin Sp.n)
  have := E.hasCoproductsOfShape_twoHom hu t' t (Fin Sq.n)
  exact exists_iso_realisation (m := 0)
    (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u)
    (fun k => (E.adjoints_comp_twoHom k).1) (fun k => (E.adjoints_comp_twoHom k).2) Sp Sq F

end FusEmbedding

end HigherFusion
