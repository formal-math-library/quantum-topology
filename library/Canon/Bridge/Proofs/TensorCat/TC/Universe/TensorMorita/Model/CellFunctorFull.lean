import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctorEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CodeMapEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeEnds
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringColumn

/-!
# Strings of length one with trivial ends

A string of length `1` between the edges of two bimodule categories that is degenerate at both
ends is that of a bimodule functor, up to an icon fixing the ends; these icons are exactly the
transformations, and the degenerate string is that of the identity.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe wk

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u

/-- In a thin category a morphism between equal objects is an identity. -/
theorem heq_id_of_isThin {A : Type u} [Category.{v} A] [Quiver.IsThin A] {a b : A} (f : a ⟶ b)
    (e : a = b) : HEq f (𝟙 a) := by
  subst e
  exact heq_of_eq (Subsingleton.elim _ _)

/-- A composite of two identities, up to equalities of objects, is one. -/
theorem heq_id_comp {A : Type u} [Category.{v} A] {a b c : A} {f : a ⟶ b} {g : b ⟶ c}
    (e : a = b) (e' : b = c) (hf : HEq f (𝟙 a)) (hg : HEq g (𝟙 b)) : HEq (f ≫ g) (𝟙 a) := by
  subst e e'
  rw [eq_of_heq hf, eq_of_heq hg, Category.comp_id]

variable {k : Type wk} [Field k]

namespace LevelHom

variable {P : Type} [Preorder P]

/-- Icons between diagrams of collages are known at the point. -/
theorem app_ext_of_eq_ofCollage {L L' : LevelData k 1 P} {B B' : Collage k P}
    (e : L = LevelData.ofCollage B) (e' : L' = LevelData.ofCollage B') {F G : LevelHom L L'}
    {η θ : F ⟶ G} (h : η.app (fullColour 1) = θ.app (fullColour 1)) : η = θ := by
  subst e e'
  exact (atPoint B B').map_injective h

end LevelHom

namespace LevelCondition

variable {C : LevelCondition k} {P R : Type} [Preorder P] [Preorder R]

/-- A string with given vertices. -/
theorem exists_eq_mk {m : ℕ} {x : C.StringCat m P R} {V : R → C.Obj m P} (h : x.1 = V) :
    ∃ s : C.StringsWith V, x = ⟨V, s⟩ := by
  subst h
  exact ⟨x.2, rfl⟩

/-- Equal strings have equal edges, colour by colour. -/
theorem heq_map_hom {m : ℕ} {x y : C.StringCat m P R} (e : x = y) {β γ : R} (h : β ≤ γ)
    (S : Fin m → Bool) : HEq ((x.2.map h).hom S) ((y.2.map h).hom S) := by
  subst e
  rfl

variable {V : Fin 2 → C.Obj 1 P} {s t : C.StringsWith V} (η : s ⟶ t)

/-- A morphism of equal strings of diagrams of a collage is an identity as soon as it is one at
the edge over the point. -/
theorem heq_id_of_edge {B : Collage k P} (hV : ∀ β, (V β).1 = LevelData.ofCollage B)
    (e : (⟨V, s⟩ : C.StringCat 1 P (Fin 2)) = ⟨V, t⟩)
    (h : HEq ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (𝟙 ((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)))) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat 1 P (Fin 2))) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  suffices η = 𝟙 s by
    subst this
    exact heq_of_eq ((C.stringIncl V).map_id s)
  refine LevelString.hom_ext fun {β γ} hh ↦ ?_
  fin_cases β <;> fin_cases γ
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm
  · exact LevelHom.app_ext_of_eq_ofCollage (hV 0) (hV 1) (eq_of_heq h)
  · exact absurd hh (by decide)
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm

/-- A morphism of equal strings that is an identity is one at every edge and colour. -/
theorem heq_id_app {m : ℕ} {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2)))) {β γ : Fin 2}
    (hh : β ≤ γ) (S : Fin m → Bool) : HEq ((η.app hh).app S) (𝟙 ((s.map hh).hom S)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (C.stringIncl V).map_injective
    ((eq_of_heq h).trans ((C.stringIncl V).map_id s).symm)
  rfl

end LevelCondition

open LevelCondition TensorMoritaDiagram

namespace FiniteBimoduleCat

/-- The code of the identity functor is the identity. -/
theorem nonempty_codeMap_id_iso {k : Type w} [Field k] {S T : FiniteTensorCat.{w, v, u} k}
    (M : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    Nonempty ((M.codeMap M).obj (BimoduleFunctor.id k S.carrier T.carrier M.carrier) ≅
      BimoduleFunctor.id k S.code.Obj T.code.Obj M.code.Obj) := by
  obtain ⟨i⟩ := (BimoduleFunctor.nonempty_ofEquivalence_comp_iso (k := k) (C := S.code.Obj)
    (D := T.code.Obj) M.codeEquivalence.symm).2
  exact ⟨BimoduleFunctor.isoOfNatIso
    (G := M.decode.comp M.encode) (Iso.refl _)
    (fun c m ↦ by
      change (μₗ M.encode.toFunctor c _ ≫ M.encode.toFunctor.map
          (𝟙 _ ≫ μₗ M.decode.toFunctor c m)) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ μₗ M.encode.toFunctor c _ ≫ M.encode.toFunctor.map (μₗ M.decode.toFunctor c m)
      simp) (fun m d ↦ by
      change (μᵣ M.encode.toFunctor _ d ≫ M.encode.toFunctor.map
          (𝟙 _ ≫ μᵣ M.decode.toFunctor m d)) ≫ 𝟙 _ =
        𝟙 _ ⊵ᵣ d ≫ μᵣ M.encode.toFunctor _ d ≫ M.encode.toFunctor.map (μᵣ M.decode.toFunctor m d)
      simp) ≪≫ i⟩

end FiniteBimoduleCat

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{wk, wk, wk + 1} k}
  {M N : FiniteBimoduleCat.{wk, wk, wk + 1} k S.carrier T.carrier}

/-- A string whose edge is, at the point, that of a bimodule functor up to an icon fixing the ends
is the string of that functor. -/
theorem exists_iso_moritaFunctor
    {s : (moritaCondition k).StringsWith ![M.moritaLevel, N.moritaLevel]}
    {x : (moritaStrings k).cat 1 1 1} (hx : x = ⟨_, s⟩)
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = M.moritaEdge)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = N.moritaEdge)
    (hl : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj)
    (hr : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj T.moritaObj)
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (u : (LevelHom.atPoint M.collage N.collage).obj (s.map (Fin.zero_le (1 : Fin 2))) ≅
      (M.collageMap N).obj F) (hu : CollageHom.FixesEnds u.hom) :
    ∃ e : x ≅ (M.moritaFunctor N).obj F, FixesEnds e.hom := by
  subst hx
  obtain ⟨i, hi⟩ := LevelString.exists_iso_of_edge (x := s)
    (y := LevelString.ofHom (LevelHom.ofCollageHom ((M.collageMap N).obj F)))
    ((LevelHom.atPoint M.collage N.collage).preimageIso
      (Y := LevelHom.ofCollageHom ((M.collageMap N).obj F)) u)
  have hi' : (i.hom.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1) = u.hom :=
    (congrArg (fun η : LevelHom.Icon _ _ ↦ η.app (fullColour 1)) hi).trans
      ((LevelHom.atPoint M.collage N.collage).map_preimage
        (Y := LevelHom.ofCollageHom ((M.collageMap N).obj F)) u.hom)
  refine ⟨((moritaCondition k).stringIncl _).mapIso i, fun j ↦ ⟨?_, ?_⟩⟩
  · fin_cases j
    · refine heq_id_of_edge _ (B := T.collage) (fun β ↦ ?_) ?_ ?_
      · exact congrArg Subtype.val (congrFun (congrArg Sigma.fst hr) β)
      · exact hr.trans (M.moritaFunctor_right N F).symm
      · refine HEq.trans (heq_of_eq ?_) (hu (SimplexCategory.δ 0))
        exact congrArg (CollageHom.restrictFunctor _).map hi'
    · refine heq_id_of_edge _ (B := S.collage) (fun β ↦ ?_) ?_ ?_
      · exact congrArg Subtype.val (congrFun (congrArg Sigma.fst hl) β)
      · exact hl.trans (M.moritaFunctor_left N F).symm
      · refine HEq.trans (heq_of_eq ?_) (hu (SimplexCategory.δ 1))
        exact congrArg (CollageHom.restrictFunctor _).map hi'
  · fin_cases j
    · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
        (h₀.trans (M.moritaFunctor_target N F).symm)
    · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
        (h₁.trans (M.moritaFunctor_source N F).symm)

/-- The vertices of a string between two bimodule categories. -/
theorem fst_eq_of_ends {x : (moritaStrings k).cat 1 1 1}
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = M.moritaEdge)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = N.moritaEdge) :
    x.1 = ![M.moritaLevel, N.moritaLevel] := by
  funext β
  fin_cases β
  · exact congrFun (congrArg Sigma.fst h₁) 0
  · exact congrFun (congrArg Sigma.fst h₀) 0

/-- Every string between two bimodule categories degenerate at the ends is that of a functor. -/
theorem exists_moritaFunctor_iso (x : (moritaStrings k).cat 1 1 1)
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = M.moritaEdge)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = N.moritaEdge)
    (hl : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj)
    (hr : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj T.moritaObj) :
    ∃ (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
      (e : x ≅ (M.moritaFunctor N).obj F), FixesEnds e.hom := by
  obtain ⟨s, rfl⟩ := exists_eq_mk (fst_eq_of_ends h₁ h₀)
  let H : CollageHom M.collage N.collage :=
    (LevelHom.atPoint M.collage N.collage).obj (s.map (Fin.zero_le (1 : Fin 2)))
  have hs : HEq (H.pullback (SimplexCategory.δ 1)) (CollageHom.id S.collage) :=
    heq_map_hom hl (Fin.zero_le (1 : Fin 2)) (fullColour 1)
  have ht : HEq (H.pullback (SimplexCategory.δ 0)) (CollageHom.id T.collage) :=
    heq_map_hom hr (Fin.zero_le (1 : Fin 2)) (fullColour 1)
  rw [SimplexCategory.δ_one_eq_const] at hs
  rw [SimplexCategory.δ_zero_eq_const] at ht
  obtain ⟨F', u, hu⟩ := Collage.exists_edgeMap_iso (M := M.code) (N := N.code) H (eq_of_heq hs)
    (eq_of_heq ht)
  have := M.isEquivalence_codeMap N
  let v := ((M.codeMap N).objObjPreimageIso F').symm
  refine ⟨_, exists_iso_moritaFunctor rfl h₁ h₀ hl hr ((M.codeMap N).objPreimage F')
    (u ≪≫ (Collage.edgeFunctor S.code T.code M.code N.code).mapIso v) ?_⟩
  intro f
  refine HEq.trans (heq_of_eq ((CollageHom.pullbackFunctor f).map_comp _ _)) ?_
  refine heq_id_comp ?_ ?_ (hu f) (Collage.edgeIcon_fixesEnds v.hom f) <;>
    rw [SimplexCategory.eq_const_of_zero f] <;> generalize f.toOrderHom 0 = i <;> fin_cases i
  exacts [eq_of_heq hs, eq_of_heq ht, rfl, rfl]

/-- The degenerate string of a bimodule category is that of the identity functor. -/
theorem exists_moritaFunctor_id_iso (M : FiniteBimoduleCat.{wk, wk, wk + 1} k S.carrier T.carrier) :
    ∃ e : ((moritaStrings k).restrB 1 1 (SimplexCategory.σ 0)).obj M.moritaEdge ≅
      (M.moritaFunctor M).obj (BimoduleFunctor.id k S.carrier T.carrier M.carrier),
        FixesEnds e.hom := by
  obtain ⟨c⟩ := M.nonempty_codeMap_id_iso
  let F := LevelHom.ofCollageHom (Collage.edgeMap
    (BimoduleFunctor.id k S.code.Obj T.code.Obj M.code.Obj))
  have hF : (homString M.moritaLevel M.moritaLevel).obj F =
      constString (R := Fin 2) M.moritaLevel := by
    refine (congrArg (homString M.moritaLevel M.moritaLevel).obj ?_).trans (homString_id _)
    exact (congrArg LevelHom.ofCollageHom Collage.edgeMap_id).trans (LevelHom.ofCollageHom_id _)
  have hx : ((moritaStrings k).restrB 1 1 (SimplexCategory.σ 0)).obj M.moritaEdge =
      (homString M.moritaLevel M.moritaLevel).obj F :=
    (restrB_constString M.moritaLevel _).trans hF.symm
  refine exists_iso_moritaFunctor hx
    ((congrArg _ (hx.trans hF)).trans (restrB_constString M.moritaLevel _))
    ((congrArg _ (hx.trans hF)).trans (restrB_constString M.moritaLevel _)) ?_ ?_ _
    ((Collage.edgeFunctor S.code T.code M.code M.code).mapIso c.symm)
    (Collage.edgeIcon_fixesEnds c.inv)
  · exact ((congrArg _ (hx.trans hF)).trans (restrA_constString M.moritaLevel _)).trans
      ((congrArg constString (Subtype.ext ((LevelData.pullback_id_ofCollage M.collage _).trans
        (congrArg LevelData.ofCollage M.collage_source)))).trans
          (restrB_constString (b := 0) (moritaCondition.ofCollage S.collage
            S.isMoritaDiagram_collage) _).symm)
  · exact ((congrArg _ (hx.trans hF)).trans (restrA_constString M.moritaLevel _)).trans
      ((congrArg constString (Subtype.ext ((LevelData.pullback_id_ofCollage M.collage _).trans
        (congrArg LevelData.ofCollage M.collage_target)))).trans
          (restrB_constString (b := 0) (moritaCondition.ofCollage T.collage
            T.isMoritaDiagram_collage) _).symm)

/-- Transformations are the morphisms of strings fixing the ends. -/
theorem moritaFunctor_map_bijective
    (F G : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨(M.moritaFunctor N).map η, M.moritaFunctor_fixesEnds N η⟩ :
        { u : (M.moritaFunctor N).obj F ⟶ (M.moritaFunctor N).obj G // FixesEnds u }) := by
  have := M.isEquivalence_codeMap N
  refine ⟨fun η θ e ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine (M.codeMap N).map_injective ((Collage.edgeIcon_bijective _ _).1 (Subtype.ext ?_))
    exact congrArg
      (fun w : LevelString.Icon _ _ ↦ (w.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (((moritaCondition k).stringIncl _).map_injective (congrArg Subtype.val e))
  · let W : Fin 2 → LevelData k 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
      fun β ↦ ((![M.moritaLevel, N.moritaLevel] :
        Fin 2 → (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))) β).1
    obtain ⟨w, rfl⟩ :=
      ((moritaCondition k).stringIncl ![M.moritaLevel, N.moritaLevel]).map_surjective
        (X := LevelString.ofHom (W := W) (LevelHom.ofCollageHom ((M.collageMap N).obj F)))
        (Y := LevelString.ofHom (W := W) (LevelHom.ofCollageHom ((M.collageMap N).obj G))) u
    let θ : (M.collageMap N).obj F ⟶ (M.collageMap N).obj G :=
      (w.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)
    have hθ : CollageHom.FixesEnds θ := fun f ↦ by
      obtain rfl | rfl : f = SimplexCategory.δ 1 ∨ f = SimplexCategory.δ 0 := by
        rw [SimplexCategory.eq_const_of_zero f]
        generalize f.toOrderHom 0 = i
        fin_cases i
        exacts [Or.inl SimplexCategory.δ_one_eq_const.symm,
          Or.inr SimplexCategory.δ_zero_eq_const.symm]
      · exact heq_id_app ((M.moritaFunctor_left N F).trans (M.moritaFunctor_left N G).symm)
          (hu 1).1 (Fin.zero_le (1 : Fin 2)) (fullColour 1)
      · exact heq_id_app ((M.moritaFunctor_right N F).trans (M.moritaFunctor_right N G).symm)
          (hu 0).1 (Fin.zero_le (1 : Fin 2)) (fullColour 1)
    obtain ⟨η', hη'⟩ := (Collage.edgeIcon_bijective _ _).2 ⟨θ, hθ⟩
    obtain ⟨η, rfl⟩ := (M.codeMap N).map_surjective η'
    refine ⟨η, Subtype.ext (congrArg ((moritaCondition k).stringIncl _).map ?_)⟩
    refine LevelString.hom_ext fun {β γ} h ↦ ?_
    fin_cases β <;> fin_cases γ
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl w _).symm
    · exact (LevelHom.atPoint M.collage N.collage).map_injective (congrArg Subtype.val hη')
    · exact absurd h (by decide)
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl w _).symm

end FiniteBimoduleCat

end Canon

end
