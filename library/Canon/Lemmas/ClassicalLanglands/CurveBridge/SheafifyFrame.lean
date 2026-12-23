import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Frames of associated sheaves

If a presheaf of modules has, on arbitrarily small neighbourhoods of every point of `U`, the
restrictions of some sections over `U` as a basis, their images form a frame of the associated
sheaf.

## Main results

* `CurveBridge.isFrame_toSheafify_of_exists_nhds`, `CurveBridge.isFrame_toSheafify`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (Presheaves sheafify toSheafify)

variable {X : Scheme.{u}} (P : Presheaves X) {ι : Type*} [Fintype ι] {U : X.Opens}
  (e : ι → P.obj (op U))

/-- Combinations of restrictions of sections of a presheaf of modules. -/
def combination {V : X.Opens} (h : V ≤ U) (a : ι → Γ(X, V)) : P.obj (op V) :=
  ∑ i, a i • (P.map (homOfLE h).op (e i) : P.obj (op V))

/-- Combinations commute with restriction. -/
theorem map_combination {V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : ι → Γ(X, V)) :
    (P.map (homOfLE h').op (combination P e h a) : P.obj (op W)) =
      combination P e (h'.trans h) fun i ↦ X.presheaf.map (homOfLE h').op (a i) := by
  refine (map_sum (P.presheaf.map (homOfLE h').op).hom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (P.map_smul (homOfLE h').op (a i) _).trans (congrArg (_ • ·) ?_)
  exact (ConcreteCategory.congr_hom
    (P.presheaf.map_comp (homOfLE h).op (homOfLE h').op) (e i)).symm

/-- The image of a combination in the associated sheaf. -/
theorem toSheafify_combination {V : X.Opens} (h : V ≤ U) (a : ι → Γ(X, V)) :
    ((toSheafify P).app (op V) (combination P e h a) : Γ(sheafify P, V)) =
      frameMap (sheafify P) (fun i ↦ (toSheafify P).app (op U) (e i)) h a := by
  refine (map_sum ((toSheafify P).app (op V)).hom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (LinearMap.map_smul ((toSheafify P).app (op V)).hom (a i) _).trans
    (congrArg (a i • ·) ?_)
  exact PresheafOfModules.naturality_apply (toSheafify P) (homOfLE h).op (e i)

/-- On sections the map to the associated sheaf is that of the presheaves of groups. -/
theorem toSheafify_app_eq (V : X.Opens) (p : P.obj (op V)) :
    ((toSheafify P).app (op V) p : Γ(sheafify P, V)) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app (op V) p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((_root_.PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 X.ringCatSheaf.obj)
      (𝟙 (sheafify P))).trans (Category.comp_id _)) (op V)) p

variable {P e}
  (he : ∀ (V : X.Opens) (h : V ≤ U), ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V),
    x ∈ W ∧ Function.Bijective (combination P e (hW.trans h)))

include he in
/-- Coefficients in the images of a basis of a presheaf are unique. -/
theorem injective_frameMap_toSheafify {V : X.Opens} (h : V ≤ U) :
    Function.Injective (frameMap (sheafify P) (fun i ↦ (toSheafify P).app (op U) (e i)) h) := by
  intro a b hab
  rw [← toSheafify_combination, ← toSheafify_combination, toSheafify_app_eq,
    toSheafify_app_eq] at hab
  have hcov := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) _ _ hab
  funext i
  refine TopCat.Presheaf.section_ext ⟨X.presheaf, X.IsSheaf⟩ V _ _ fun x hx ↦ ?_
  obtain ⟨W₀, j, hW₀, hxW₀⟩ := hcov x hx
  obtain ⟨W, hWW₀, hxW, hbij⟩ := he W₀ (j.le.trans h) x hxW₀
  have h0 : combination P e (j.le.trans h) (fun i ↦ X.presheaf.map (homOfLE j.le).op (a i)) =
      combination P e (j.le.trans h) fun i ↦ X.presheaf.map (homOfLE j.le).op (b i) :=
    (map_combination P e h j.le a).symm.trans (hW₀.trans (map_combination P e h j.le b))
  have h1 := congrArg (fun q : P.obj (op W₀) ↦ (P.map (homOfLE hWW₀).op q : P.obj (op W))) h0
  simp only [map_combination] at h1
  have h2 := congrFun (hbij.1 h1) i
  have h3 := congrArg (X.presheaf.germ W x hxW) h2
  simp only [TopCat.Presheaf.germ_res_apply] at h3
  exact h3

include he in
/-- **The images of sections which are a basis of a presheaf near each point form a frame of the
associated sheaf.** -/
theorem isFrame_toSheafify_of_exists_nhds :
    IsFrame (sheafify P) fun i ↦ ((toSheafify P).app (op U) (e i) : Γ(sheafify P, U)) := by
  intro V h
  refine ⟨injective_frameMap_toSheafify he h, fun s ↦ ?_⟩
  have hloc : ∀ x : V, ∃ (W : X.Opens) (_ : x.1 ∈ W) (hWV : W ≤ V) (a : ι → Γ(X, W)),
      frameMap (sheafify P) (fun i ↦ (toSheafify P).app (op U) (e i)) (hWV.trans h) a =
        (sheafify P).presheaf.map (homOfLE hWV).op s := fun x ↦ by
    obtain ⟨W₀, j, ⟨p, hp⟩, hxW₀⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) s x.1 x.2
    obtain ⟨W, hWW₀, hxW, hbij⟩ := he W₀ (j.le.trans h) x.1 hxW₀
    obtain ⟨a, ha⟩ := hbij.2 (P.map (homOfLE hWW₀).op p : P.obj (op W))
    refine ⟨W, hxW, hWW₀.trans j.le, a, ?_⟩
    rw [← toSheafify_combination, ha]
    refine (toSheafify_app_eq P W _).trans ?_
    refine (NatTrans.naturality_apply
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
      (homOfLE hWW₀).op p).trans ((congrArg _ hp).trans ?_)
    exact (ConcreteCategory.congr_hom
      ((sheafify P).presheaf.map_comp j.op (homOfLE hWW₀).op) s).symm
  choose W hxW hWV a ha using hloc
  have hres {A B : X.Opens} (hA : A ≤ V) (hBA : B ≤ A) (c : ι → Γ(X, A)) :
      frameMap (sheafify P) (fun i ↦ (toSheafify P).app (op U) (e i)) (hBA.trans (hA.trans h))
          (fun i ↦ X.presheaf.map (homOfLE hBA).op (c i)) =
        (sheafify P).presheaf.map (homOfLE hBA).op
          (frameMap (sheafify P) (fun i ↦ (toSheafify P).app (op U) (e i)) (hA.trans h) c) := by
    simp only [frameMap, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_
      ((sheafify P).map_smul (homOfLE hBA) (c i) _).symm
    refine congrArg _ ?_
    exact (Scheme.Modules.sectionRes_sectionRes (sheafify P) (hA.trans h) hBA _).symm
  let O : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
  have hc : ∀ i, ∃ c : Γ(X, V), ∀ x, X.presheaf.map (homOfLE (hWV x)).op c = a x i := fun i ↦ by
    have hcompat : TopCat.Presheaf.IsCompatible O.1 W fun x ↦ a x i := fun x y ↦ by
      refine congrFun
        (injective_frameMap_toSheafify he
          ((inf_le_left : W x ⊓ W y ≤ W x).trans ((hWV x).trans h))
          ((hres (hWV x) inf_le_left (a x)).trans
            (Eq.trans ?_ (hres (hWV y) inf_le_right (a y)).symm))) i
      rw [ha, ha, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
    obtain ⟨c, hc, -⟩ := O.existsUnique_gluing' W V (fun x ↦ homOfLE (hWV x))
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) (fun x ↦ a x i) hcompat
    exact ⟨c, hc⟩
  choose c hc using hc
  refine ⟨c, TopCat.Presheaf.section_ext ⟨(sheafify P).presheaf, (sheafify P).isSheaf⟩ V _ _
    fun x hx ↦ ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply (sheafify P).presheaf (homOfLE (hWV ⟨x, hx⟩)) x
      (hxW ⟨x, hx⟩) s, ← ha ⟨x, hx⟩]
  refine (TopCat.Presheaf.germ_res_apply (sheafify P).presheaf (homOfLE (hWV ⟨x, hx⟩)) x
    (hxW ⟨x, hx⟩) _).symm.trans (congrArg _ ?_)
  rw [← hres le_rfl (hWV ⟨x, hx⟩) c]
  exact congrArg _ (funext fun i ↦ hc i ⟨x, hx⟩)

omit he in
/-- **The images of a basis of a presheaf form a frame of the associated sheaf.** -/
theorem isFrame_toSheafify
    (hb : ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective (combination P e h)) :
    IsFrame (sheafify P) fun i ↦ ((toSheafify P).app (op U) (e i) : Γ(sheafify P, U)) :=
  isFrame_toSheafify_of_exists_nhds fun V h _ hx ↦ ⟨V, le_rfl, hx, hb V h⟩

end ClassicalLanglands.CurveBridge
