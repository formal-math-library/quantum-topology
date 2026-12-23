import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleExistence
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctorFull
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CodeMapEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.RegularCode
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringInvertible
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringReindex

/-!
# Invertible strings between bimodule categories

The string of a bimodule functor is invertible exactly when the functor is an equivalence. The
degenerate edge of a finite tensor category is joined to its regular bimodule category, and every
diagram on an edge between two finite tensor categories to a bimodule category, by invertible
strings that are degenerate at both ends.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace LevelString

/-- A string of length `1` is determined by its edges and its comparisons with identities. -/
theorem eq_of_edges {V : Fin 2 → LevelData k m P} {x y : LevelString V}
    (hm : ∀ {β γ : Fin 2} (h : β ≤ γ), x.map h = y.map h)
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : x = y := by
  obtain ⟨M, I, K, _, ix, cx⟩ := x
  obtain ⟨M', I', K', _, iy, cy⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ hm h
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' := by
    funext β γ δ h h'
    obtain rfl | rfl : β = γ ∨ γ = δ := by omega
    · refine Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ ?_)
      exact (cancel_epi ((((M h').hom S).app i j e).map
        ((LevelString.cellIso (I β) S e).app X).hom)).1
          ((ix h' S e X).trans (iy h' S e X).symm)
    · refine Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ ?_)
      exact (cancel_epi ((LevelString.cellIso (I γ) S e).app
        ((((M h).hom S).app i j e).obj X)).hom).1
          ((cx h S e X).trans (cy h S e X).symm)
  rfl

end LevelString

namespace LevelCondition

variable {C : LevelCondition k}

/-- A string of length `1` between constant strings at one diagram whose edge is the identity is
constant. -/
theorem eq_constString {x : C.StringCat m P (Fin 2)} {L : C.Obj m P}
    (h₁ : (restrictVertices (SimplexCategory.δ 1).toOrderHom).obj x = constString (R := Fin 1) L)
    (h₀ : (restrictVertices (SimplexCategory.δ 0).toOrderHom).obj x = constString (R := Fin 1) L)
    (h : HEq (x.2.map (Fin.zero_le (1 : Fin 2))) (LevelHom.id L.1)) :
    x = constString (R := Fin 2) L := by
  replace h₁ := (Functor.congr_obj (restrictStrings_id_eq_reindexStrings _) x).symm.trans h₁
  replace h₀ := (Functor.congr_obj (restrictStrings_id_eq_reindexStrings _) x).symm.trans h₀
  have key : ∀ {a b : C.StringCat m P (Fin 1)}, a = b →
      HEq (a.2.map (le_refl (0 : Fin 1))) (b.2.map (le_refl (0 : Fin 1))) ∧
        HEq (a.2.idIso 0) (b.2.idIso 0) := by
    rintro a _ rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨V, s⟩ := x
  obtain rfl : V = fun _ ↦ L := funext fun β ↦ by
    fin_cases β
    exacts [congrFun (congrArg Sigma.fst h₁) 0, congrFun (congrArg Sigma.fst h₀) 0]
  refine congrArg (Sigma.mk _) (LevelString.eq_of_edges (fun {β γ} hh ↦ ?_) fun β ↦ ?_)
  · fin_cases β <;> fin_cases γ <;> (try exact absurd hh (by decide))
    exacts [eq_of_heq (key h₁).1, eq_of_heq h, eq_of_heq (key h₀).1]
  · fin_cases β
    exacts [(key h₁).2, (key h₀).2]

/-- Restriction to vertices commutes with restriction of the diagrams. -/
theorem restrictVertices_restrictStrings {Q R R' : Type} [Preorder Q] [Preorder R] [Preorder R']
    (a : C.StringCat m P R) (f : Q →o P) (g : R' →o R) :
    (restrictVertices g).obj ((restrictStrings (ColourMap.id m) f OrderHom.id).obj a) =
      (restrictStrings (ColourMap.id m) f OrderHom.id).obj ((restrictVertices g).obj a) :=
  (Functor.congr_obj (restrictStrings_comp (ColourMap.id m) f OrderHom.id (ColourMap.id m)
    OrderHom.id g) a).symm.trans (Functor.congr_obj (restrictStrings_comp (ColourMap.id m)
      OrderHom.id g (ColourMap.id m) f OrderHom.id) a)

/-- A morphism between the vertices of two strings of length `0` is the edge of a string of length
`1` between them. -/
theorem exists_string_edge (x y : C.StringCat m P (Fin 1)) (F : LevelHom (x.1 0).1 (y.1 0).1) :
    ∃ f : C.StringCat m P (Fin 2),
      (restrictVertices (SimplexCategory.δ 1).toOrderHom).obj f = x ∧
        (restrictVertices (SimplexCategory.δ 0).toOrderHom).obj f = y ∧
          HEq (f.2.map (Fin.zero_le (1 : Fin 2))) F := by
  obtain ⟨f, h₁, h₀, V, e₀, e₁, i₀, i₁, G, hG, rfl⟩ := exists_string_ends x y F
  exact ⟨_, h₁, h₀, hG⟩

end LevelCondition

open LevelCondition

namespace moritaStrings

/-- A morphism of the collages of two strings of length `0` on an edge whose functors are
equivalences and which is the identity over both points is the edge of an invertible string between
them degenerate over both points. -/
theorem exists_invertible_string {S T : FiniteTensorCat.{w, w, w + 1} k}
    (x y : (moritaStrings k).cat 1 1 0) {E E' : CollageData k ⦋1⦌} (hE : E.IsMoritaDiagram)
    (hE' : E'.IsMoritaDiagram) (hx : x.1 0 = moritaCondition.ofCollage E hE)
    (hy : y.1 0 = moritaCondition.ofCollage E' hE')
    (hx₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj x = S.moritaObj)
    (hx₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj x = T.moritaObj)
    (hy₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj y = S.moritaObj)
    (hy₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj y = T.moritaObj)
    (H : CollageHom E E') (hH : ∀ i j h, (H.app i j h).IsEquivalence)
    (hS : HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 0)) (CollageHom.id S.collage))
    (hT : HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 1)) (CollageHom.id T.collage)) :
    ∃ f : (moritaStrings k).cat 1 1 1,
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj f = y ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj T.moritaObj := by
  obtain ⟨F, hF⟩ : ∃ F : LevelHom (x.1 0).1 (y.1 0).1, HEq F (LevelHom.ofCollageHom H) := by
    have key : ∀ a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)),
        a = moritaCondition.ofCollage E hE → b = moritaCondition.ofCollage E' hE' →
        ∃ F : LevelHom a.1 b.1, HEq F (LevelHom.ofCollageHom H) := by
      rintro _ _ rfl rfl
      exact ⟨_, HEq.rfl⟩
    exact key _ _ hx hy
  obtain ⟨f, h₁, h₀, hf⟩ := exists_string_edge (C := moritaCondition k) x y F
  have v₀ : f.1 0 = moritaCondition.ofCollage E hE :=
    (f.1 0).pullback_id.symm.trans ((congrFun (congrArg Sigma.fst h₁) 0).trans hx)
  have v₁ : f.1 1 = moritaCondition.ofCollage E' hE' :=
    (f.1 1).pullback_id.symm.trans ((congrFun (congrArg Sigma.fst h₀) 0).trans hy)
  have equiv : ∀ (a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)))
      (G : LevelHom a.1 b.1), a = moritaCondition.ofCollage E hE →
      b = moritaCondition.ofCollage E' hE' → HEq G (LevelHom.ofCollageHom H) →
      ∀ i j h, ((G.hom (fullColour 1)).app i j h).IsEquivalence := by
    rintro _ _ G rfl rfl hG
    cases eq_of_heq hG
    exact hH
  have degenerate : ∀ (R : FiniteTensorCat.{w, w, w + 1} k)
      (δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
      ((moritaStrings k).restrA 1 δ 0).obj x = R.moritaObj →
      ((moritaStrings k).restrA 1 δ 0).obj y = R.moritaObj →
      HEq (H.pullback δ) (CollageHom.id R.collage) →
      ((moritaStrings k).restrA 1 δ 1).obj f =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj R.moritaObj := by
    intro R δ hxR hyR hHR
    refine (eq_constString (x := ((moritaStrings k).restrA 1 δ 1).obj f)
      (L := moritaCondition.ofCollage R.collage R.isMoritaDiagram_collage)
      ((restrictVertices_restrictStrings (C := moritaCondition k) f δ.toOrderHom _).trans
        ((congrArg (restrictStrings (ColourMap.id 1) δ.toOrderHom OrderHom.id).obj h₁).trans hxR))
      ((restrictVertices_restrictStrings (C := moritaCondition k) f δ.toOrderHom _).trans
        ((congrArg (restrictStrings (ColourMap.id 1) δ.toOrderHom OrderHom.id).obj h₀).trans hyR))
      ?_).trans
        (restrB_constString (C := moritaCondition k) (b := 0) _ (SimplexCategory.σ 0)).symm
    have hpull : ∀ (a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)))
        (G : LevelHom a.1 b.1), a = moritaCondition.ofCollage E hE →
        b = moritaCondition.ofCollage E' hE' → HEq G (LevelHom.ofCollageHom H) →
        HEq (G.pullback (ColourMap.id 1) δ.toOrderHom)
          (LevelHom.ofCollageHom (H.pullback δ)) := by
      rintro _ _ G rfl rfl hG
      cases eq_of_heq hG
      exact LevelHom.pullback_ofCollageHom H δ.toOrderHom
    have eE : ∀ (z : (moritaStrings k).cat 1 1 0) (B : CollageData k ⦋1⦌) hB,
        z.1 0 = moritaCondition.ofCollage B hB →
        ((moritaStrings k).restrA 1 δ 0).obj z = R.moritaObj → B.pullback δ = R.collage :=
      fun z B hB hz hzR ↦
        (congrArg (fun L : (moritaCondition k).Obj 1 _ ↦
          (L.1.collage (fullColour 1)).restrict δ.toOrderHom) hz).symm.trans
            (congrArg (fun w : (moritaStrings k).cat 1 0 0 ↦ (w.1 0).1.collage (fullColour 1)) hzR)
    refine (hpull _ _ _ v₀ v₁ (hf.trans hF)).trans ((LevelHom.heq_ofCollageHom
      (eE x E hE hx hxR) (eE y E' hE' hy hyR) hHR).trans (heq_of_eq ?_))
    exact LevelHom.ofCollageHom_id _
  exact ⟨f, (moritaCondition.isInvertibleString_iff f).2 (equiv _ _ _ v₀ v₁ (hf.trans hF)), h₁, h₀,
    degenerate S _ hx₁ hy₁ (by rwa [SimplexCategory.δ_one_eq_const]),
    degenerate T _ hx₀ hy₀ (by rwa [SimplexCategory.δ_zero_eq_const])⟩

end moritaStrings

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier}

/-- The code of a bimodule functor is an equivalence of categories exactly when the functor is. -/
theorem isEquivalence_codeMap_obj_iff
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    ((M.codeMap N).obj F).toFunctor.IsEquivalence ↔ F.toFunctor.IsEquivalence := by
  have := BimoduleFunctor.isEquivalence_toFunctor M.isBimoduleEquivalence_decode
  have := BimoduleFunctor.isEquivalence_toFunctor N.isBimoduleEquivalence_encode
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (M.decode.toFunctor ⋙ F.toFunctor ⋙ N.encode.toFunctor).IsEquivalence := h
    have := Functor.isEquivalence_of_comp_left M.decode.toFunctor
      (F.toFunctor ⋙ N.encode.toFunctor)
    exact Functor.isEquivalence_of_comp_right F.toFunctor N.encode.toFunctor
  · exact inferInstanceAs (M.decode.toFunctor ⋙ F.toFunctor ⋙ N.encode.toFunctor).IsEquivalence

/-- The string of a bimodule functor is invertible exactly when the functor is an equivalence of
bimodule categories. -/
theorem isInvertibleString_moritaFunctor_iff
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌))
      ((M.moritaFunctor N).obj F) ↔ F.IsBimoduleEquivalence := by
  refine (moritaCondition.isInvertibleString_iff _).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (isEquivalence_codeMap_obj_iff F).1 (h 0 1 (by decide))
    exact F.isBimoduleEquivalence_of_isEquivalence
  · have := (isEquivalence_codeMap_obj_iff F).2 (BimoduleFunctor.isEquivalence_toFunctor h)
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    exacts [inferInstanceAs (𝟭 S.code.Obj).IsEquivalence, this,
      inferInstanceAs (𝟭 T.code.Obj).IsEquivalence]

end FiniteBimoduleCat

namespace moritaStrings

/-- The degenerate edge of a finite tensor category is joined to its regular bimodule category by
an invertible string degenerate at the ends. -/
theorem exists_regular (S : FiniteTensorCat.{w, w, w + 1} k) :
    ∃ f : (moritaStrings k).cat 1 1 1,
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f =
          ((moritaStrings k).restrA 1 (SimplexCategory.σ 0) 0).obj S.moritaObj ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj f =
          (FiniteTensorCat.regularBimodule k S).moritaEdge ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj := by
  let := BimoduleCategory.regular k S.code.Obj
  let M := FiniteTensorCat.regularBimodule k S
  have degenerate (δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) : ((moritaStrings k).restrA 1 δ 0).obj
      (((moritaStrings k).restrA 1 (SimplexCategory.σ 0) 0).obj S.moritaObj) = S.moritaObj := by
    refine (congrArg _ (restrA_constString _ _)).trans ((restrA_constString _ _).trans ?_)
    have e : (SimplexCategory.σ (0 : Fin 1)).toOrderHom.comp δ.toOrderHom = OrderHom.id :=
      OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    exact congrArg constString (Subtype.ext ((LevelData.pullback_comp _ _ _ _ _).symm.trans
      ((congrArg (LevelData.pullback _ _) e).trans (LevelData.pullback_id _))))
  refine exists_invertible_string _ _ (Collage.isMoritaDiagram_edge S.code S.code S.code)
    M.isMoritaDiagram_collage ?_ rfl ?_ ?_ M.moritaEdge_source M.moritaEdge_target
    (Collage.edgeMap S.encodeRegular) (fun i j h ↦ ?_)
    (heq_of_eq (Collage.edgeMap_pullback_source _)) (heq_of_eq (Collage.edgeMap_pullback_target _))
  · exact Subtype.ext ((LevelData.pullback_id_ofCollage S.collage _).trans
      (congrArg LevelData.ofCollage (Collage.point_pullback_degenerate S.code)))
  · exact degenerate _
  · exact degenerate _
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [inferInstanceAs (𝟭 S.code.Obj).IsEquivalence,
      inferInstanceAs S.encodeRegular.toFunctor.IsEquivalence,
      inferInstanceAs (𝟭 S.code.Obj).IsEquivalence]

/-- Every diagram on an edge between two finite tensor categories is joined to a bimodule category
by an invertible string degenerate at the ends. -/
theorem exists_bimodule {S T : FiniteTensorCat.{w, w, w + 1} k} (x : (moritaStrings k).cat 1 1 0)
    (hx₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj x = S.moritaObj)
    (hx₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj x = T.moritaObj) :
    ∃ (M : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier) (f : (moritaStrings k).cat 1 1 1),
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj f = M.moritaEdge ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj T.moritaObj := by
  let E : CollageData k ⦋1⦌ := (x.1 0).1.collage (fullColour 1)
  have h : ∀ (δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (R : FiniteTensorCat.{w, w, w + 1} k),
      ((moritaStrings k).restrA 1 δ 0).obj x = R.moritaObj → E.pullback δ = R.collage :=
    fun δ R hR ↦
      congrArg (fun w : (moritaStrings k).cat 1 0 0 ↦ (w.1 0).1.collage (fullColour 1)) hR
  obtain ⟨M, H, hH, hS, hT⟩ := exists_collageHom_edge (S := S) (T := T) E
    (by rw [← SimplexCategory.δ_one_eq_const]; exact h _ S hx₁)
    (by rw [← SimplexCategory.δ_zero_eq_const]; exact h _ T hx₀)
  exact ⟨M, exists_invertible_string x M.moritaEdge ((x.1 0).2.1.isMoritaDiagram _)
    M.isMoritaDiagram_collage (moritaCondition.eq_ofCollage _) rfl hx₁ hx₀ M.moritaEdge_source
    M.moritaEdge_target H hH hS hT⟩

end moritaStrings

end Canon

end
