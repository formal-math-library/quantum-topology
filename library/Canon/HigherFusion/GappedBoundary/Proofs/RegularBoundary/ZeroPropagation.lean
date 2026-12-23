import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.CompositeSides
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.LiftOver
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrow
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ZeroClass
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Propagation of zero along the boundary of the disc

In a presented 3-category of finite tensor categories suppose that a cell of level `(1, 1, 2)`
has as long edge in the last direction a degenerate label of a bimodule category `R` out of
`Vect`, that its middle 2-morphism is a composite along the unit object of a 2-morphism with
another one, and that this first factor is a composite of a 2-morphism all of whose lifts have
only identities as endomorphisms with another one.  Then `R` is zero.

## Main results

* `HigherFusion.isZero_of_trivial_circle`: `R` is zero.
-/

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

universe u

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}

/-- A labelled bimodule category whose component of edges is that of a zero one is zero. -/
theorem isZero_of_labelPoint_eq {M R : FinBimodCat k C D}
    (h : SSet.π₀.mk (labelPoint P M) = SSet.π₀.mk (labelPoint P R))
    (hM : ∀ m : M.carrier, IsZero m) (r : R.carrier) : IsZero r := by
  obtain ⟨u, v, huv⟩ := exists_iso_of_arrowClass_eq P.complete (oneClass P M) (oneClass P R)
    ((arrowClass_homMk P.complete (P.one M)).trans
      (h.trans (arrowClass_homMk P.complete (P.one R)).symm))
  obtain ⟨U, hU⟩ := exists_oneClass_eq P u.hom
  obtain ⟨V, hV⟩ := exists_oneClass_eq P v.hom
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite U M
  obtain ⟨S, ⟨c'⟩⟩ := FinBimodCat.exists_composite Q V
  obtain ⟨e⟩ := (oneClass_eq_iff P (M := S) (N := R)).1 (by
    rw [oneClass_comp P c', oneClass_comp P c, hU, hV, Category.assoc, ← huv])
  exact isZero_of_equivalence e
    (isZero_composite_of_left c' (isZero_composite_of_right c hM)) r

/-- The composite along the unit with a first factor which is a composite of a 2-morphism without
endomorphisms has zero classes. -/
theorem exists_zero_composite
    (c : (((A.obj (1 : ℕ)).curry _⦋2⦌).curry _⦋1⦌).Obj)
    (d : (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj)
    (hfirst : SSet.π₀.mk (objMap ((curryMap ((A.obj (1 : ℕ)).curry.δ 2)).app (op ⦋1⦌)) c) =
      SSet.π₀.mk (objMap (((A.obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1) d))
    (hc : ∀ i : Fin 3, SSet.π₀.mk
        ((((A.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map
        (toZero ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).op).app
          (op ⦋0⦌) (![P.obj (FinTensorCat.vect k), P.obj (FinTensorCat.vect k), P.obj D] i)))
    (hd : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : (oneHom (A.obj (1 : ℕ)) a b).Obj)
      (θ : (twoHom (A.obj (1 : ℕ)) f g).Obj),
      IsEquivalentObj (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌)
        (objMap (TCPresentation.doubleArrowMap _ f g) θ)
        (objMap (((A.obj (1 : ℕ)).curry _⦋1⦌).curry.δ 2) d) →
      ∀ η : ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ).Obj,
        IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ) η
          ((twoHom (A.obj (1 : ℕ)) f g).idHom θ)) :
    ∃ e : ((oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj D)).zeroSlice _⦋1⦌) _⦋0⦌,
      SSet.π₀.mk (((TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) _ _).app _).app (op ⦋0⦌) e) =
          SSet.π₀.mk (objMap ((curryMap ((A.obj (1 : ℕ)).curry.δ 1)).app (op ⦋1⦌)) c) ∧
        ∀ {a b : (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj D)).Obj}
          (ψ : hoCat.mk a ⟶ hoCat.mk b),
          arrowClass (isCompleteNFoldSegal_oneHom P _ D) ψ = SSet.π₀.mk e →
            IsZeroClass P ψ := by
  let X := A.obj (1 : ℕ)
  let v := FinTensorCat.vect k
  let W := X.compSpace (P.obj v) (P.obj v) (P.obj D)
  have hW : IsCompleteNFoldSegal W :=
    BraidedDualizability.Reading.isCompleteNFoldSegal_compSpace P.complete _ _ _
  have hY₀ := isCompleteNFoldSegal_oneHom P v v
  obtain ⟨t, ht⟩ := exists_compSpace_point P.complete
    (K := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) c hc
  obtain ⟨w₀, hw₀⟩ := objZero_surjective W
    ((W.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) t)
  obtain ⟨w₁, hw₁⟩ := objZero_surjective W
    ((W.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) t)
  obtain ⟨φ, hφ⟩ := exists_arrowClass_eq hW (x := w₀) (y := w₁) t fun i => by
    fin_cases i
    · exact congrArg SSet.π₀.mk hw₀.symm
    · exact congrArg SSet.π₀.mk hw₁.symm
  have ht₁ : SSet.π₀.mk (((TCPresentation.homSpaceArrow X (P.obj v) (P.obj v)).app _).app (op ⦋0⦌)
      (((X.compFirst (P.obj v) (P.obj v) (P.obj D)).app _).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map ((consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))).op).app (op ⦋0⦌) d) := by
    refine Eq.trans (congrArg SSet.π₀.mk ?_) hfirst
    refine (congrArg (fun g => g.app (op ⦋0⦌) t) (compFirst_app_comp_fst X _ _ _ _)).trans ?_
    exact congrArg _ ht
  obtain ⟨s, hs, hs₁⟩ := exists_homSpace_point_over P.complete
    ((consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 _) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) d _ ht₁
  have hfirst' : IsZeroClass P
      ((hoCat.map (X.compFirst (P.obj v) (P.obj v) (P.obj D))).map φ) := by
    refine IsZeroClass.of_triangle (P := P) s
      (fun ψ hψ => IsZeroClass.of_trivial ψ _ hd _ hψ ?_) _ ?_
    · refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq ((X.curry _⦋1⦌).map
        ((consFunctor 1).map ((SimplexCategory.δ 2, 𝟙 _) :
          ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))).op) hs)
      exact congrArg (fun g => g.app (op ⦋0⦌) s)
        ((TCPresentation.homSpaceArrow X (P.obj v) (P.obj v)).naturality
          ((consFunctor 1).map ((SimplexCategory.δ 2, 𝟙 _) :
            ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))).op)
    · rw [arrowClass_map hW hY₀, hφ]
      exact (SSet.mapπ₀_mk _ _).trans hs₁.symm
  refine ⟨((X.compComposite (P.obj v) (P.obj v) (P.obj D)).app _).app (op ⦋0⦌) t, ?_,
    fun ψ hψ => ?_⟩
  · refine congrArg SSet.π₀.mk ?_
    refine (congrArg (fun g => g.app (op ⦋0⦌) t) (compComposite_app_comp_fst X _ _ _ _)).trans ?_
    exact congrArg _ ht
  · refine (hfirst'.horizontal φ).of_arrowClass ψ ?_
    rw [hψ, arrowClass_map hW (isCompleteNFoldSegal_oneHom P v D), hφ]
    exact SSet.mapπ₀_mk _ _

variable {P} in
/-- In a space of 2-morphisms a triangle through a zero functor whose long edge is an identity
starts at a zero functor. -/
theorem isZeroClass_of_triangle_degenerate {M N : FinBimodCat k C D} (F : M ⟶ N)
    (hF : ∀ m, IsZero (F.toFunctor.obj m))
    (z : ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).zeroSlice _⦋2⦌) _⦋0⦌)
    (h₁ : SSet.π₀.mk (((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).objZero (P.two F)))
    (u : (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).Obj)
    (hu : SSet.π₀.mk (((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).zeroSlice.δ 1).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).map
        (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌) u)) :
    ∃ G : M ⟶ N, IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two G) u ∧
      ∀ m, IsZero (G.toFunctor.obj m) := by
  let Z := twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)
  have hZ : IsCompleteNFoldSegal Z :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D) _ _
  have hlab : ∀ j : Fin 3, ∃ F : M ⟶ N, SSet.π₀.mk
      ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op ⦋0⦌) z) =
        SSet.π₀.mk (Z.objZero (P.two F)) := fun j => by
    obtain ⟨o, ho⟩ := objZero_surjective Z
      ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op ⦋0⦌) z)
    obtain ⟨F, hF⟩ := P.two_essSurj o
    exact ⟨F, (congrArg SSet.π₀.mk ho).symm.trans ((π₀_mk_objZero_eq_iff Z _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hZ _ _).1 hF).symm)⟩
  obtain ⟨F₀, hF₀⟩ := hlab 0
  obtain ⟨F₂, hF₂⟩ := hlab 2
  have side : ∀ (l i j : Fin 3) {a b : Z.Obj},
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ l = SimplexCategory.const ⦋0⦌ ⦋2⦌ i →
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ l = SimplexCategory.const ⦋0⦌ ⦋2⦌ j →
      SSet.π₀.mk ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌) z) =
        SSet.π₀.mk (Z.objZero a) →
      SSet.π₀.mk ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op ⦋0⦌) z) =
        SSet.π₀.mk (Z.objZero b) →
      ∀ e : Fin 2, SSet.π₀.mk ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op ⦋0⦌)
        ((Z.zeroSlice.δ l).app (op ⦋0⦌) z)) = SSet.π₀.mk (Z.objZero (![a, b] e)) := by
    intro l i j a b hi hj ha hb e
    refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) z)
      (Z.zeroSlice.map_comp _ _)).symm).trans ?_
    rw [← op_comp]
    fin_cases e
    · exact (congrArg (fun φ => SSet.π₀.mk ((Z.zeroSlice.map (Quiver.Hom.op φ)).app (op ⦋0⦌) z))
        hi).trans ha
    · exact (congrArg (fun φ => SSet.π₀.mk ((Z.zeroSlice.map (Quiver.Hom.op φ)).app (op ⦋0⦌) z))
        hj).trans hb
  obtain ⟨f₂, hf₂⟩ := exists_arrowClass_eq hZ (x := P.two F₀) (y := P.two F)
    ((Z.zeroSlice.δ 2).app (op ⦋0⦌) z) (side 2 0 1 (by decide) (by decide) hF₀ h₁)
  obtain ⟨f₀, hf₀⟩ := exists_arrowClass_eq hZ (x := P.two F) (y := P.two F₂)
    ((Z.zeroSlice.δ 0).app (op ⦋0⦌) z) (side 0 1 2 (by decide) (by decide) h₁ hF₂)
  obtain ⟨w, hw⟩ := exists_comp_arrowClass hZ f₂ f₀ z hf₂ hf₀
  have hid : (Z.zeroSlice.σ 0).app (op ⦋0⦌) (Z.objZero u) =
      (Z.map (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌) u :=
    (congrArg (fun t => t.app (op ⦋0⦌) u) (Z.map_comp
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
      ((consFunctor 0).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 _) :
        ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋0⦌, zeroIndex 0))).op)).symm.trans
      (congrArg (fun φ => (Z.map (Quiver.Hom.op φ)).app (op ⦋0⦌) u) (hom_zeroIndex_ext _ _))
  obtain ⟨i, j, hij⟩ := exists_iso_of_arrowClass_eq hZ (f₂ ≫ w.hom ≫ f₀) (𝟙 (hoCat.mk u))
    (hw.trans (hu.trans ((arrowClass_id hZ u).trans (congrArg SSet.π₀.mk hid)).symm))
  obtain ⟨G, hG⟩ := P.two_essSurj u
  obtain ⟨l⟩ := hoCat.nonempty_iso_of_isEquivalentObj hG
  have := isEquivalence_threeFunctor P M N
  obtain ⟨p, hp⟩ := (threeFunctor P M N).map_surjective (X := G) (Y := F)
    (l.hom ≫ i.hom ≫ f₂)
  obtain ⟨q, hq⟩ := (threeFunctor P M N).map_surjective (X := F) (Y := G)
    (w.hom ≫ f₀ ≫ j.hom ≫ l.inv)
  have hpq : 𝟙 G = p ≫ q := (threeFunctor P M N).map_injective (by
    rw [Functor.map_comp, hp, hq, CategoryTheory.Functor.map_id]
    refine (l.hom_inv_id.symm.trans (congrArg (l.hom ≫ ·) ((Category.id_comp l.inv).symm.trans
      (congrArg (· ≫ l.inv) hij)))).trans ?_
    simp only [Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (l.hom ≫ ·) (Category.assoc _ _ _))).symm)
  refine ⟨G, hG, fun m => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  refine (congrArg (fun t : G ⟶ G => t.1.app m) hpq).trans ?_
  rw [show (p ≫ q).1.app m = p.1.app m ≫ q.1.app m from rfl,
    (hF m).eq_zero_of_tgt (p.1.app m), zero_comp]

/-- Naturality of a map of diagrams of simplicial sets, read on vertices. -/
private theorem app_map_vertex {I : Type*} [Category I] {F G : I ⥤ SSet.{0}} (τ : F ⟶ G)
    {a b : I} (φ : a ⟶ b) (x : (F.obj a) _⦋0⦌) :
    (τ.app b).app (op ⦋0⦌) ((F.map φ).app (op ⦋0⦌) x) =
      (G.map φ).app (op ⦋0⦌) ((τ.app a).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x) (τ.naturality φ)

variable {P} in
/-- A cell of 1-morphisms whose long edge is degenerate and whose middle 2-morphism is zero
starts at the identity of a zero bimodule category. -/
theorem exists_one_zero_of_degenerate
    (xY : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).obj
      (op ((consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌)
    (hm : ∀ {a b : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
      (ψ : hoCat.mk a ⟶ hoCat.mk b),
      arrowClass (isCompleteNFoldSegal_oneHom P C D) ψ =
        SSet.π₀.mk (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).map ((consFunctor 1).map
          ((𝟙 _, fun _ => SimplexCategory.const _ _ 1) :
              ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op).app (op ⦋0⦌) xY) →
        IsZeroClass P ψ)
    (a₀ : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj)
    (hdeg : SSet.π₀.mk (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).map ((consFunctor 1).map
        ((𝟙 _, (consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 _) :
            ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
          ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op).app (op ⦋0⦌) xY) =
      SSet.π₀.mk (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).map (toZero _).op).app
        (op ⦋0⦌) a₀)) :
    ∃ M : FinBimodCat k C D, IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))
      (P.one M) a₀ ∧ ∀ m : M.carrier, IsZero m := by
  let Y := oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)
  have hY := isCompleteNFoldSegal_oneHom P C D
  let g₁ : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
    fun _ => SimplexCategory.const _ _ 1
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun _ => SimplexCategory.const _ _ 0
  let t₂ : (Y.zeroSlice _⦋1⦌) _⦋0⦌ := (Y.map ((consFunctor 1).map ((𝟙 _, g₁) :
    ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op).app (op ⦋0⦌) xY
  obtain ⟨M, N, T, hT⟩ := exists_twoClass_arrowClass_eq P t₂
  obtain ⟨z, hz⟩ : ∃ z : ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).zeroSlice _⦋2⦌) _⦋0⦌,
      ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _).app (op ⦋0⦌) z = xY := by
    let g₀ : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
      fun _ => SimplexCategory.const _ _ 0
    let α : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶
        (consFunctor 1).obj (⦋0⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) :=
      (consFunctor 1).map ((𝟙 _, g₁) : ((⦋0⦌, zeroIndex 1) : SimplexCategory × _) ⟶
        (⦋0⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))
    refine exists_homSpace_point hY (x := P.one M) (y := P.one N) xY (g₀ ≫ α) fun i => ?_
    have hcomm : (Y.map α.op).app (op ⦋0⦌) (((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌) xY) =
        (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) t₂ := by
      refine (congrArg (fun t => t.app (op ⦋0⦌) xY) (Y.map_comp
        ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
          ((⦋0⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op α.op)).symm.trans
        (Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) xY) (Y.map_comp
          ((consFunctor 1).map ((𝟙 _, g₁) : ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op
          ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
            ((⦋0⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 1))).op)))
      refine congrArg (fun φ => (Y.map φ).app (op ⦋0⦌) xY) (congrArg Quiver.Hom.op ?_)
      funext l
      refine Fin.cases ?_ (fun l => ?_) l <;> rfl
    refine ((congrArg SSet.π₀.mk ((congrArg (fun t => t.app (op ⦋0⦌) (((Y.curry.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌) xY))
      (Y.map_comp α.op g₀.op)).trans (congrArg (fun e => (Y.map g₀.op).app (op ⦋0⦌) e)
          hcomm))).trans
        ?_)
    have he := (congrArg (SSet.mapπ₀ (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
      hT).symm.trans (arrowClass_end hY (twoClass P T) i)
    rw [SSet.mapπ₀_mk] at he
    refine (π₀_mk_app_eq (Y.map g₀.op) he).trans (congrArg SSet.π₀.mk ?_)
    refine (congrArg (fun t => t.app (op ⦋0⦌) (![P.one M, P.one N] i)) (Y.map_comp
      (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op g₀.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (g₀ ≫ toZero _) (𝟙 _), op_id, Y.map_id]
    rfl
  let Z := twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)
  have hg : ∀ (o : Z.Obj), (Z.map g.op).app (op ⦋0⦌) (Z.objZero o) = o := fun o => by
    refine (congrArg (fun t => t.app (op ⦋0⦌) o)
      (Z.map_comp (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op g.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, Z.map_id]
    rfl
  obtain ⟨F, hF₁⟩ : ∃ F : M ⟶ N, SSet.π₀.mk
      ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op ⦋0⦌) z) =
        SSet.π₀.mk (Z.objZero (P.two F)) := by
    obtain ⟨o, ho⟩ := objZero_surjective Z
      ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op ⦋0⦌) z)
    obtain ⟨F, hF⟩ := P.two_essSurj o
    exact ⟨F, (congrArg SSet.π₀.mk ho).symm.trans ((π₀_mk_objZero_eq_iff Z _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY _ _)
        _ _).1 hF).symm)⟩
  have hF : ∀ m, IsZero (F.toFunctor.obj m) := by
    refine IsZeroClass.isZero_obj (P := P) (hm (twoClass P F) ?_)
    refine (arrowClass_homMk hY (P.two F)).trans ?_
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg (objMap _) (hg (P.two F)).symm)) ?_
    refine (π₀_mk_app_eq ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _)
      (π₀_mk_app_eq (Z.map g.op) hF₁.symm)).trans ?_
    refine congrArg SSet.π₀.mk ?_
    refine (congrArg (fun e => ((TCPresentation.homSpaceArrow Y _ _).app _).app (op ⦋0⦌) e)
      (congrArg (fun t => t.app (op ⦋0⦌) z) (Z.map_comp ((consFunctor 0).map
        ((SimplexCategory.const ⦋0⦌ ⦋2⦌ 1, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))).op g.op)).symm).trans ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌) z)
      ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).naturality
        (g ≫ (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ 1, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))).op)).trans ?_
    refine (congrArg (fun e => ((Y.curry _⦋1⦌).map _).app (op ⦋0⦌) e) hz).trans ?_
    refine congrArg (fun φ => (Y.map φ).app (op ⦋0⦌) xY) (congrArg Quiver.Hom.op ?_)
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rfl
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      rfl
  let w₁ : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    fun _ => SimplexCategory.const _ _ 0
  let z' : (Z.zeroSlice _⦋1⦌) _⦋0⦌ := (Z.zeroSlice.δ 1).app (op ⦋0⦌) z
  let e₀ : (Y.zeroSlice _⦋1⦌) _⦋0⦌ :=
    (Y.map (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) a₀
  have hz' : SSet.π₀.mk (((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _).app (op ⦋0⦌)
      z') = SSet.π₀.mk (((Y.curry _⦋1⦌).map
        (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌) e₀) := by
    have h₁ : ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _).app (op ⦋0⦌) z' =
        (Y.map ((consFunctor 1).map ((𝟙 _, (consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 _) :
            ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
          ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).op).app (op ⦋0⦌) xY := by
      have h := congrArg (fun t => t.app (op ⦋0⦌) z)
        ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).naturality
          ((consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 _) :
            ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))).op)
      exact h.trans (congrArg _ hz)
    refine ((congrArg SSet.π₀.mk h₁).trans hdeg).trans (congrArg SSet.π₀.mk ?_)
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) a₀) (Y.map_comp
      (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op
      ((consFunctor 1).map ((𝟙 _, toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :
        ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
          (⦋1⦌, zeroIndex 1))).op))
    exact congrArg (fun φ => (Y.map (Quiver.Hom.op φ)).app (op ⦋0⦌) a₀) (hom_zeroIndex_ext _ _)
  let u : Z.Obj := (Z.map w₁.op).app (op ⦋0⦌) z'
  have hu : SSet.π₀.mk z' = SSet.π₀.mk ((Z.map (toZero _).op).app (op ⦋0⦌) u) :=
    π₀_mk_eq_degenerate hY w₁ (toZero _) (hom_zeroIndex_ext _ _) z' e₀ hz'
  obtain ⟨G, hG, hG₀⟩ := isZeroClass_of_triangle_degenerate F hF z hF₁ u hu
  have ha₀ : arrowClass hY (twoClass P G) = arrowClass hY (𝟙 (hoCat.mk a₀)) := by
    refine (arrowClass_homMk hY (P.two G)).trans ?_
    refine (π₀_mk_app_eq ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _)
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY _ _) _ _).1
        hG)).trans ?_
    have hn : ((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _).app (op ⦋0⦌)
        ((Z.map w₁.op).app (op ⦋0⦌) z') = ((Y.curry _⦋1⦌).map w₁.op).app (op ⦋0⦌)
          (((TCPresentation.homSpaceArrow Y (P.one M) (P.one N)).app _).app (op ⦋0⦌) z') := by
      exact app_map_vertex (TCPresentation.homSpaceArrow Y (P.one M) (P.one N)) w₁.op z'
    refine ((congrArg SSet.π₀.mk hn).trans
        (π₀_mk_app_eq ((Y.curry _⦋1⦌).map w₁.op) hz')).trans ?_
    refine Eq.trans ?_ (arrowClass_id hY a₀).symm
    refine congrArg SSet.π₀.mk ?_
    have h₂ : ((Y.curry _⦋1⦌).map w₁.op).app (op ⦋0⦌) (((Y.curry _⦋1⦌).map
        (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌) e₀) = e₀ := by
      refine (congrArg (fun t => t.app (op ⦋0⦌) e₀) ((Y.curry _⦋1⦌).map_comp
        (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op w₁.op)).symm.trans ?_
      rw [← op_comp, hom_zeroIndex_ext (w₁ ≫ toZero _) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    have h₃ : (Y.zeroSlice.σ 0).app (op ⦋0⦌) (Y.objZero a₀) = e₀ :=
      (congrArg (fun t => t.app (op ⦋0⦌) a₀) (Y.map_comp
        (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op
        ((consFunctor 1).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 _) :
          ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋0⦌, zeroIndex 1))).op)).symm.trans
        (congrArg (fun φ => (Y.map (Quiver.Hom.op φ)).app (op ⦋0⦌) a₀) (hom_zeroIndex_ext _ _))
    exact h₂.trans h₃.symm
  obtain ⟨M₀, hM₀⟩ := P.one_essSurj a₀
  obtain ⟨i₀⟩ := hoCat.nonempty_iso_of_isEquivalentObj hM₀
  refine ⟨M₀, hM₀, IsZeroClass.isZero_obj (P := P) (H := 𝟙 M₀) ?_⟩
  have hGz : IsZeroClass P (twoClass P G) :=
    ⟨M, N, 𝟙 _, G, 𝟙 _, by rw [Category.id_comp, Category.comp_id], hG₀⟩
  have h := ((hGz.of_arrowClass (𝟙 (hoCat.mk a₀)) ha₀).comp_right i₀.inv).comp_left i₀.hom
  rwa [Category.id_comp, Iso.hom_inv_id, ← twoClass_id] at h

/-- **Zero propagates.** -/
theorem isZero_of_trivial_circle (R : FinBimodCat k (FinTensorCat.vect k) D)
    (x : ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj)
    (m : (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (c : (((A.obj (1 : ℕ)).curry _⦋2⦌).curry _⦋1⦌).Obj)
    (d : (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj)
    (hlong : SSet.π₀.mk
        (objMap ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) x) =
      SSet.π₀.mk ((((A.obj (1 : ℕ)).curry _⦋1⦌).map
        (toZero ((consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).op).app
          (op ⦋0⦌) (labelPoint P R)))
    (hmiddle : SSet.π₀.mk (objMap ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op) x) =
      SSet.π₀.mk ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).objZero m))
    (hcomp : SSet.π₀.mk (objMap
        ((curryMap ((A.obj (1 : ℕ)).curry.δ 1)).app (op ⦋1⦌)) c) = SSet.π₀.mk m)
    (hfirst : SSet.π₀.mk (objMap ((curryMap ((A.obj (1 : ℕ)).curry.δ 2)).app (op ⦋1⦌)) c) =
      SSet.π₀.mk (objMap (((A.obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1) d))
    (hc : ∀ i : Fin 3, SSet.π₀.mk
        ((((A.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map
        (toZero ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).op).app
          (op ⦋0⦌) (![P.obj (FinTensorCat.vect k), P.obj (FinTensorCat.vect k), P.obj D] i)))
    (hd : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : (oneHom (A.obj (1 : ℕ)) a b).Obj)
      (θ : (twoHom (A.obj (1 : ℕ)) f g).Obj),
      IsEquivalentObj (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌)
        (objMap (TCPresentation.doubleArrowMap _ f g) θ)
        (objMap (((A.obj (1 : ℕ)).curry _⦋1⦌).curry.δ 2) d) →
      ∀ η : ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ).Obj,
        IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ) η
          ((twoHom (A.obj (1 : ℕ)) f g).idHom θ))
    (r : R.carrier) : IsZero r := by
  let X := A.obj (1 : ℕ)
  let v := FinTensorCat.vect k
  obtain ⟨t₂, ht₂, hzero⟩ := exists_zero_composite P c d hfirst hc hd
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) := fun _ =>
    SimplexCategory.const _ _ 0
  let g₁ : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
    fun _ => SimplexCategory.const _ _ 1
  let v₁ : (consFunctor 1).obj (⦋1⦌, zeroIndex 1) ⟶
      (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) :=
    (consFunctor 1).map ((𝟙 _, g₁) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))
  let V := (X.curry _⦋1⦌).curry _⦋1⦌
  have hmid : SSet.π₀.mk (((X.curry _⦋1⦌).map v₁.op).app (op ⦋0⦌) x) = SSet.π₀.mk m := by
    have e₁ : (V.map g.op).app (op ⦋0⦌) (objMap (V.curry.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op) x) =
          ((X.curry _⦋1⦌).map v₁.op).app (op ⦋0⦌) x := by
      refine (congrArg (fun t => t.app (op ⦋0⦌) x) (V.map_comp
        ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ 1, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))).op g.op)).symm.trans ?_
      refine congrArg (fun φ => ((X.curry _⦋1⦌).map φ).app (op ⦋0⦌) x)
        (congrArg Quiver.Hom.op ?_)
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · rfl
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        rfl
    have e₂ : (V.map g.op).app (op ⦋0⦌) (V.objZero m) = m := by
      refine (congrArg (fun t => t.app (op ⦋0⦌) m)
        (V.map_comp (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op g.op)).symm.trans ?_
      rw [← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, V.map_id]
      rfl
    exact ((congrArg SSet.π₀.mk e₁).symm.trans (π₀_mk_app_eq (V.map g.op) hmiddle)).trans
      (congrArg SSet.π₀.mk e₂)
  obtain ⟨xY, hxY, hxY₁⟩ := exists_homSpace_point_over P.complete v₁ x t₂
    ((ht₂.trans hcomp).trans hmid.symm)
  let L : (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶
      (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) :=
    (consFunctor 1).map ((𝟙 _, (consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 _) :
        ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
      ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))
  let Y := oneHom X (P.obj v) (P.obj D)
  have hxR : SSet.π₀.mk (((TCPresentation.homSpaceArrow X (P.obj v) (P.obj D)).app _).app (op ⦋0⦌)
      ((Y.map L.op).app (op ⦋0⦌) xY)) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map (toZero _).op).app (op ⦋0⦌) (labelPoint P R)) :=
    ((congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) xY)
      ((TCPresentation.homSpaceArrow X (P.obj v) (P.obj D)).naturality L.op))).trans
        (π₀_mk_app_eq ((X.curry _⦋1⦌).map L.op) hxY)).trans hlong
  let w : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :=
    fun _ => SimplexCategory.const _ _ 0
  have hdeg := π₀_mk_eq_degenerate P.complete w (toZero _) (hom_zeroIndex_ext _ _)
    ((Y.map L.op).app (op ⦋0⦌) xY) (labelPoint P R) hxR
  obtain ⟨M, hM, hM₀⟩ := exists_one_zero_of_degenerate (P := P) xY
    (fun ψ hψ => hzero ψ (hψ.trans hxY₁)) _ hdeg
  refine isZero_of_labelPoint_eq P ?_ hM₀ r
  refine (π₀_mk_app_eq ((TCPresentation.homSpaceArrow X (P.obj v) (P.obj D)).app _)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_oneHom P v D) _ _).1
      hM)).trans ?_
  refine ((congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) ((Y.map L.op).app (op ⦋0⦌) xY))
    ((TCPresentation.homSpaceArrow X (P.obj v) (P.obj D)).naturality w.op))).trans
      (π₀_mk_app_eq ((X.curry _⦋1⦌).map w.op) hxR)).trans ?_
  refine congrArg SSet.π₀.mk ((congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P R))
    ((X.curry _⦋1⦌).map_comp (toZero _).op w.op)).symm.trans ?_)
  rw [← op_comp, hom_zeroIndex_ext (w ≫ toZero _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

end HigherFusion
