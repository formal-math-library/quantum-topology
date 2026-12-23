import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointChains

/-!
# Caps of points joined by paths

An arrow of chains between two chains of one entry is the arrow of totals of an arrow of the
entries.  So a path of ground chains between the chains of two points is that of an arrow of
points, and the cap of the end after the path beside its reversal is the cap of the start.

## Main results

* `HigherCat.GammaFibred.Mor.exists_eq_ofArrow`
* `HigherCat.Bridge.comp_capChain`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open Fam

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

/-- An arrow between the totals of two chains of one entry is that of an arrow of the entries. -/
theorem Mor.exists_eq_ofArrow {n : K} {e e' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : Mor hP n)
    (hs : f.src = ofPoint e) (ht : f.tgt = ofPoint e') : ∃ v : e ⟶ e', f = ofArrow hP v := by
  obtain ⟨X, Y, f⟩ := f
  obtain rfl : X = ofPoint e := hs
  obtain rfl : Y = ofPoint e' := ht
  have h : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  have hF : (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))).toFunctor = 𝟭 _ := by
    rw [h]
    exact congrArg (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶
      P.obj (((1 : ℕ) : SegalGamma), n) => F.toFunctor) (P.map_id _)
  refine ⟨eqToHom (fold_one e).symm ≫ (ofPointHom hP e ≫ f ≫ inv (ofPointHom hP e')) ≫
    eqToHom (fold_one e'), ?_⟩
  refine congrArg (Mor.mk (ofPoint e) (ofPoint e')) ?_
  rw [ofArrowHom, Functor.congr_hom hF]
  simp

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}

/-- The chain of a point is the chain of its entry. -/
theorem groundPoint_eq_ofPoint (hA : IsSegalDiagram A) {a : ℕ}
    (z : Bridge.levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a) :
    groundPoint hA z = Fam.ofPoint (P := hoFunctor (isSegalDiagram_ground hA)) (k := 1)
      (n := op ⦋a⦌)
      (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :=
  Fam.ext' rfl fun c => by
    change Fin 1 at c
    obtain rfl := Subsingleton.elim c 0
    exact (Fam.segal_one _).symm

/-- A path of ground chains between the chains of two points, and its image under a map of the
ground, are those of an arrow of points. -/
theorem exists_map_ofArrow_of_groundPoint (hA : IsSegalDiagram A) (σ : ground A ⟶ ground A)
    {a : ℕ} {z z' : Bridge.levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a}
    {t : (groundCalculus hA).Mor a} (ts : (groundCalculus hA).src t = groundPoint hA z)
    (tt : (groundCalculus hA).tgt t = groundPoint hA z') :
    ∃ v : (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) ⟶
        ⟨z'⟩,
      (groundHom hA).mor t = Mor.ofArrow (k := 1) (n := op ⦋a⦌) (hasSegalEquivalences_hoFunctor hA)
        ((HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _) (hZ' := hA.row _ _)
          (((groundMap A).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌))).map v) ∧
      (groundHom hA).mor ((groundEndo hA σ).mor t) =
        Mor.ofArrow (k := 1) (n := op ⦋a⦌) (hasSegalEquivalences_hoFunctor hA)
        ((HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _)
            (hZ' := (isSegalDiagram_ground hA).row _ _)
            ((σ.app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)) ⋙
          HoPoint.map (hZ' := hA.row _ _)
            (((groundMap A).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌))).map v) := by
  obtain ⟨v, rfl⟩ := Mor.exists_eq_ofArrow (P := hoFunctor (isSegalDiagram_ground hA))
    (n := op ⦋a⦌) (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
    (e := (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋a⦌))))
    (e' := (⟨z'⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋a⦌)))) t
    (ts.trans (groundPoint_eq_ofPoint hA z)) (tt.trans (groundPoint_eq_ofPoint hA z'))
  refine ⟨v, ?_, ?_⟩
  · exact Mor.map_ofArrow (P := hoFunctor (isSegalDiagram_ground hA)) (P' := hoFunctor hA)
      (hP := hasSegalEquivalences_hoFunctor _) (hasSegalEquivalences_hoFunctor hA)
      (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) v
  · refine (congrArg (groundHom hA).mor (Mor.map_ofArrow
      (P := hoFunctor (isSegalDiagram_ground hA)) (P' := hoFunctor (isSegalDiagram_ground hA))
      (hP := hasSegalEquivalences_hoFunctor _) (hasSegalEquivalences_hoFunctor _)
      (hoFunctorMap (isSegalDiagram_ground hA) (isSegalDiagram_ground hA) σ) v)).trans ?_
    exact Mor.map_ofArrow (P := hoFunctor (isSegalDiagram_ground hA)) (P' := hoFunctor hA)
      (hP := hasSegalEquivalences_hoFunctor _) (hasSegalEquivalences_hoFunctor hA)
      (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) _

/-- An arrow of totals which arrows of points carry to another one is carried to it by paths of
ground chains beside their images. -/
theorem comp_eq_of_map_arrows (hA : IsSegalDiagram A) (σ : ground A ⟶ ground A) {a : ℕ}
    {F G : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋a⦌)}
    (hF : F = HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _) (hZ' := hA.row _ _)
      (((groundMap A).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)))
    (hG : G = HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _)
        (hZ' := (isSegalDiagram_ground hA).row _ _)
        ((σ.app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)) ⋙ F)
    {z z' : Bridge.levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a}
    {c c' : Mor (hasSegalEquivalences_hoFunctor hA) (op ⦋a⦌)}
    (H : ∀ (v : (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma)
        (op ⦋a⦌))) ⟶ ⟨z'⟩) (h : (Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor hA)
        (F.map v)) (Mor.ofArrow (hasSegalEquivalences_hoFunctor hA) (G.map v))).tgt = c'.src),
      Mor.comp (Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor hA) (F.map v))
        (Mor.ofArrow (hasSegalEquivalences_hoFunctor hA) (G.map v))) c' h = c)
    {t : (groundCalculus hA).Mor a} (ts : (groundCalculus hA).src t = groundPoint hA z)
    (tt : (groundCalculus hA).tgt t = groundPoint hA z')
    (h : (weakCalculus hA).tgt ((weakCalculus hA).tenM ((groundHom hA).mor t)
      ((groundHom hA).mor ((groundEndo hA σ).mor t))) = (weakCalculus hA).src c') :
    (weakCalculus hA).comp ((weakCalculus hA).tenM ((groundHom hA).mor t)
      ((groundHom hA).mor ((groundEndo hA σ).mor t))) c' h = c := by
  subst hG hF
  obtain ⟨v, hp, hq⟩ := exists_map_ofArrow_of_groundPoint hA σ ts tt
  have e := congrArg₂ (Mor.tenM (hP := hasSegalEquivalences_hoFunctor hA)) hp hq
  exact (Mor.comp_congr _ e rfl h (e ▸ h)).trans (H v _)

end HigherCat.GammaFibred

namespace HigherCat.Bridge

open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

/-- An arrow of points carries the cap of its end to the cap of its start. -/
theorem comp_capChain_map {a : ℕ} (ha : a ≤ 1) {x y : GroundPoints S hn hgood hj₀ hj a}
    (v : x ⟶ y)
    (h : (Mor.tenM (Mor.ofArrow (cellsEquivalences S hn hgood hj₀ hj)
        ((pointsFun S hn hgood hj₀ hj a).map v))
      (Mor.ofArrow (cellsEquivalences S hn hgood hj₀ hj)
        ((partnerFun S hn hgood hj₀ hj a).map v))).tgt =
      (capChain S hn hgood hj₀ hj ha y).src) :
    Mor.comp (Mor.tenM (Mor.ofArrow (cellsEquivalences S hn hgood hj₀ hj)
        ((pointsFun S hn hgood hj₀ hj a).map v))
      (Mor.ofArrow (cellsEquivalences S hn hgood hj₀ hj)
        ((partnerFun S hn hgood hj₀ hj a).map v)))
      (capChain S hn hgood hj₀ hj ha y) h = capChain S hn hgood hj₀ hj ha x := by
  have := isIso_strandFst S hn hgood hj₀ hj ha true
  have := isIso_strandSnd S hn hgood hj₀ hj ha true
  refine Mor.comp_capMor (cellsEquivalences S hn hgood hj₀ hj) _ _
    ((pairFun S hn hgood hj₀ hj true a ha).map v)
    ((emptyFun S hn hgood hj₀ hj a ha).map v) ?_ ?_ ?_ h
  · rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact ((strandFst S hn hgood hj₀ hj ha true).naturality v).symm
  · rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact ((strandSnd S hn hgood hj₀ hj ha true).naturality v).symm
  · exact (capEdge S hn hgood hj₀ hj ha).naturality v

/-- **A path of ground chains carries the cap of its end to that of its start.** -/
theorem comp_capChain {a : ℕ} (ha : a ≤ 1)
    (z z' : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a)
    (t : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).Mor a)
    (ts : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).src t =
      groundPoint (cellsSegal S hn hgood hj₀ hj) z)
    (tt : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).tgt t =
      groundPoint (cellsSegal S hn hgood hj₀ hj) z')
    (h : (weakCalculus (cellsSegal S hn hgood hj₀ hj)).tgt
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor t)
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor
          ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).mor t))) =
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).src
        (capChain S hn hgood hj₀ hj ha ⟨z'⟩)) :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).comp
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor t)
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor
          ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).mor t)))
      (capChain S hn hgood hj₀ hj ha ⟨z'⟩) h = capChain S hn hgood hj₀ hj ha ⟨z⟩ := by
  exact comp_eq_of_map_arrows (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)
    (pointsFun_eq S hn hgood hj₀ hj) (partnerFun_eq S hn hgood hj₀ hj)
    (fun v h' => comp_capChain_map S hn hgood hj₀ hj ha v h') ts tt h

end HigherCat.Bridge
