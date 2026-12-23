/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ExtendRange

/-!
# Rigidity of a sheaf of modules supported on an irreducible set

Let `M` and `N` be sheaves of modules that are isomorphic on the members of an open cover of `W`,
let `N` vanish away from a preirreducible set `S`, and suppose that on an open meeting `S` two
isomorphisms differ by an automorphism of `M` over `W` and are equal once they are equal near a
point of `S`. Then `M` and `N` are isomorphic over `W`. This glues the local comparisons of two
simple D-modules with support `S`, whose automorphisms are the constants.

## Main results

* `SheafOfModules.overRestrict`: restriction of a map over an open to a smaller one.
* `SheafOfModules.exists_isIso_over_of_rigid`.
-/

universe u w

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- The restriction of a map over an open to a smaller open. -/
def overRestrict {V V' : Opens X} (f : M.over V ⟶ N.over V) (h : V' ≤ V) :
    M.over V' ⟶ N.over V' :=
  ⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (overApp f ((leOfHom T.unop.hom).trans h)) (overApp_add f _))
      naturality := fun T T' i => by
        ext x
        exact (overApp_map f ((leOfHom T.unop.hom).trans h) ((leOfHom T'.unop.hom).trans h)
          (leOfHom i.unop.left) x).symm }
    fun T r x => overApp_smul f ((leOfHom T.unop.hom).trans h) r x⟩

theorem overApp_overRestrict {V V' T : Opens X} (f : M.over V ⟶ N.over V) (h : V' ≤ V)
    (hT : T ≤ V') (x : M.val.obj (op T)) :
    overApp (overRestrict f h) hT x = overApp f (hT.trans h) x :=
  rfl

theorem overApp_comp {L : SheafOfModules.{u} R} {V T : Opens X} (f : M.over V ⟶ N.over V)
    (g : N.over V ⟶ L.over V) (hT : T ≤ V) (x : M.val.obj (op T)) :
    overApp (f ≫ g) hT x = overApp g hT (overApp f hT x) :=
  rfl

/-- A map over an open which is bijective on all sections is an isomorphism. -/
theorem isIso_over_of_bijective {V : Opens X} (f : M.over V ⟶ N.over V)
    (h : ∀ (T : Opens X) (hT : T ≤ V), Function.Bijective (overApp f hT)) : IsIso f := by
  let F := SheafOfModules.forget (R.over V) ⋙ PresheafOfModules.toPresheaf _
  have : ∀ T, IsIso ((F.map f).app T) := fun T =>
    (ConcreteCategory.isIso_iff_bijective _).2 (h T.unop.left (leOfHom T.unop.hom))
  have : IsIso (F.map f) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ F

/-- Compatible maps over the members of an open cover come from a map over the union. -/
theorem exists_overApp_eq_of_cover {W : Opens X} {ι : Type w} (U : ι → Opens X)
    (hU : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i) (φ : ∀ i, M.over (U i) ⟶ N.over (U i))
    (hφ : ∀ (i j : ι) (T : Opens X) (hi : T ≤ U i) (hj : T ≤ U j) (x : M.val.obj (op T)),
      overApp (φ i) hi x = overApp (φ j) hj x) :
    ∃ f : M.over W ⟶ N.over W, ∀ (i : ι) (T : Opens X) (hi : T ≤ U i) (x : M.val.obj (op T)),
      overApp f (hi.trans (hU i)) x = overApp (φ i) hi x := by
  have hT : ∀ (T : Opens X), T ≤ W → ∀ x : M.val.obj (op T), ∃! y : N.val.obj (op T), ∀ i,
      N.val.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op y =
        overApp (φ i) inf_le_right (M.val.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op x) := by
    intro T hTW x
    refine (abSheaf N).existsUnique_gluing' (fun i => T ⊓ U i) T (fun i => homOfLE inf_le_left)
      (fun y hy => ?_) _ fun i j => ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hTW hy))
      exact Opens.mem_iSup.2 ⟨i, hy, hi⟩
    · refine (overApp_map (φ i) (inf_le_right : T ⊓ U i ≤ U i) (inf_le_left.trans inf_le_right)
        (inf_le_left : (T ⊓ U i) ⊓ (T ⊓ U j) ≤ T ⊓ U i) _).trans ?_
      refine (Eq.trans ?_ (overApp_map (φ j) (inf_le_right : T ⊓ U j ≤ U j)
        (inf_le_right.trans inf_le_right) (inf_le_right : (T ⊓ U i) ⊓ (T ⊓ U j) ≤ T ⊓ U j) _).symm)
      exact (hφ i j _ _ (inf_le_right.trans inf_le_right) _).trans
        (congrArg _ (res_res M _ _ _ _ x))
  choose F hF hFu using hT
  have hFnat : ∀ {T T' : Opens X} (hT : T ≤ W) (hT' : T' ≤ W) (h : T' ≤ T) (x : M.val.obj (op T)),
      F T' hT' (M.val.map (homOfLE h).op x) = N.val.map (homOfLE h).op (F T hT x) := by
    intro T T' hT hT' h x
    refine (hFu T' hT' _ _ fun i => ?_).symm
    refine (res_res N (homOfLE h).op (homOfLE (inf_le_left : T' ⊓ U i ≤ T')).op
      (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op (homOfLE (inf_le_inf_right (U i) h)).op _).trans ?_
    refine (congrArg _ (hF T hT x i)).trans ?_
    refine (overApp_map (φ i) (inf_le_right : T ⊓ U i ≤ U i) inf_le_right
      (inf_le_inf_right (U i) h) _).trans ?_
    exact congrArg _ (res_res M _ _ _ _ x)
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom (AddMonoidHom.mk' (F T.unop.left (leOfHom T.unop.hom))
        fun x y => (hFu _ _ _ _ fun i => (map_add _ _ _).trans
          ((congrArg₂ (· + ·) (hF _ _ x i) (hF _ _ y i)).trans ((overApp_add (φ i) _ _ _).symm.trans
            (congrArg _ (map_add _ x y).symm)))).symm)
      naturality := fun T T' i => by
        ext x
        exact hFnat _ _ (leOfHom i.unop.left) x }
    fun T r x => (hFu _ _ _ _ fun i => ?_).symm⟩, fun i T hi x => ?_⟩
  · refine (PresheafOfModules.map_smul N.val _ r _).trans ?_
    refine (congrArg _ (hF _ _ x i)).trans ?_
    refine (overApp_smul (φ i) _ _ _).symm.trans (congrArg _ ?_)
    exact (PresheafOfModules.map_smul M.val _ r x).symm
  · refine (hFu T _ x _ fun j => ?_).symm
    rw [overApp_map (φ i) hi (inf_le_left.trans hi) inf_le_left x]
    exact hφ i j _ _ _ _

/-- **Rigidity along an irreducible support.** Sheaves of modules isomorphic on the members of a
cover are isomorphic if isomorphisms on opens meeting the support differ by global automorphisms
and are determined near any point of the support. -/
theorem exists_isIso_over_of_rigid {W : Opens X} {S : Set X}
    (hS : IsPreirreducible (S ∩ W)) {ι : Type w} (U : ι → Opens X) (hU : ∀ i, U i ≤ W)
    (hcov : W ≤ ⨆ i, U i) (φ : ∀ i, M.over (U i) ⟶ N.over (U i)) [∀ i, IsIso (φ i)]
    (hzero : ∀ V ≤ W, Disjoint (V : Set X) S → Subsingleton (N.val.obj (op V)))
    (hdet : ∀ (V V' : Opens X) (h : V' ≤ V), V ≤ W → ((V' : Set X) ∩ S).Nonempty →
      ∀ f g : M.over V ⟶ N.over V, [IsIso f] → [IsIso g] →
        overRestrict f h = overRestrict g h → f = g)
    (hext : ∀ (V : Opens X) (h : V ≤ W), ((V : Set X) ∩ S).Nonempty →
      ∀ f g : M.over V ⟶ N.over V, [IsIso f] → [IsIso g] →
        ∃ (c : M.over W ⟶ M.over W) (_ : IsIso c), overRestrict c h ≫ f = g) :
    ∃ f : M.over W ⟶ N.over W, IsIso f := by
  classical
  have hbij : ∀ {A B : SheafOfModules.{u} R} {V : Opens X} (f : A.over V ⟶ B.over V) [IsIso f]
      (T : Opens X) (hT : T ≤ V), Function.Bijective (overApp f hT) := by
    intro A B V f _ T hT
    refine Function.bijective_iff_has_inverse.2 ⟨overApp (inv f) hT, fun x => ?_, fun x => ?_⟩
    · rw [← overApp_comp, IsIso.hom_inv_id]
      rfl
    · rw [← overApp_comp, IsIso.inv_hom_id]
      rfl
  have hres : ∀ {A B : SheafOfModules.{u} R} {V V' : Opens X} (f : A.over V ⟶ B.over V) [IsIso f]
      (h : V' ≤ V), IsIso (overRestrict f h) := fun f _ h =>
    isIso_over_of_bijective _ fun T hT => hbij f T (hT.trans h)
  -- the corrected local isomorphisms
  have key : ∃ ψ : ∀ i, M.over (U i) ⟶ N.over (U i), (∀ i, IsIso (ψ i)) ∧
      ∀ (i j : ι) (T : Opens X) (hi : T ≤ U i) (hj : T ≤ U j) (x : M.val.obj (op T)),
        overApp (ψ i) hi x = overApp (ψ j) hj x := by
    by_cases h0 : ∃ i₀, ((U i₀ : Set X) ∩ S).Nonempty
    · obtain ⟨i₀, hi₀⟩ := h0
      have hmeet : ∀ i, ((U i : Set X) ∩ S).Nonempty →
          (((U i ⊓ U i₀ : Opens X) : Set X) ∩ S).Nonempty := by
        rintro i ⟨x, hx, hxS⟩
        obtain ⟨y, hy, hy0⟩ := hi₀
        obtain ⟨z, ⟨hzS, -⟩, hz⟩ := hS (U i) (U i₀) (U i).isOpen (U i₀).isOpen
          ⟨x, ⟨hxS, hU i hx⟩, hx⟩ ⟨y, ⟨hy0, hU i₀ hy⟩, hy⟩
        exact ⟨z, hz, hzS⟩
      have hc : ∀ i, ∃ (c : M.over W ⟶ M.over W) (_ : IsIso c), ((U i : Set X) ∩ S).Nonempty →
          overRestrict c ((inf_le_left : U i ⊓ U i₀ ≤ U i).trans (hU i)) ≫
              overRestrict (φ i) inf_le_left =
            overRestrict (φ i₀) inf_le_right := by
        intro i
        by_cases hi : ((U i : Set X) ∩ S).Nonempty
        · have := hres (φ i) (inf_le_left : U i ⊓ U i₀ ≤ U i)
          have := hres (φ i₀) (inf_le_right : U i ⊓ U i₀ ≤ U i₀)
          obtain ⟨c, hc, e⟩ := hext (U i ⊓ U i₀) (inf_le_left.trans (hU i)) (hmeet i hi)
            (overRestrict (φ i) inf_le_left) (overRestrict (φ i₀) inf_le_right)
          exact ⟨c, hc, fun _ => e⟩
        · exact ⟨𝟙 _, inferInstance, fun h => absurd h hi⟩
      choose c hciso hc using hc
      have hψ : ∀ i, IsIso (overRestrict (c i) (hU i) ≫ φ i) := fun i => by
        have := hciso i
        have := hres (c i) (hU i)
        infer_instance
      refine ⟨fun i => overRestrict (c i) (hU i) ≫ φ i, hψ, fun i j T hi hj x => ?_⟩
      have hagree : ∀ i, ((U i : Set X) ∩ S).Nonempty →
          ∀ (T : Opens X) (hi : T ≤ U i) (hi' : T ≤ U i₀) (x : M.val.obj (op T)),
            overApp (overRestrict (c i) (hU i) ≫ φ i) hi x = overApp (φ i₀) hi' x :=
        fun i hiS T hi hi' x =>
          congrArg (fun f => overApp f (le_inf hi hi') x) (hc i hiS)
      by_cases hTS : ((T : Set X) ∩ S).Nonempty
      · obtain ⟨z, hzT, hzS⟩ := hTS
        obtain ⟨y, hy, hy0⟩ := hi₀
        obtain ⟨w, ⟨hwS, -⟩, hw⟩ := hS T (U i₀) T.isOpen (U i₀).isOpen
          ⟨z, ⟨hzS, hU i (hi hzT)⟩, hzT⟩ ⟨y, ⟨hy0, hU i₀ hy⟩, hy⟩
        have := hψ i
        have := hψ j
        have := hres (overRestrict (c i) (hU i) ≫ φ i) hi
        have := hres (overRestrict (c j) (hU j) ≫ φ j) hj
        have e := hdet T (T ⊓ U i₀) inf_le_left (hi.trans (hU i)) ⟨w, hw, hwS⟩
          (overRestrict (overRestrict (c i) (hU i) ≫ φ i) hi)
          (overRestrict (overRestrict (c j) (hU j) ≫ φ j) hj) (by
            ext ⟨V⟩ y
            have hV := leOfHom V.hom
            exact (hagree i ⟨z, hi hzT, hzS⟩ V.left ((hV.trans inf_le_left).trans hi)
              (hV.trans inf_le_right) y).trans (hagree j ⟨z, hj hzT, hzS⟩ V.left
                ((hV.trans inf_le_left).trans hj) (hV.trans inf_le_right) y).symm)
        exact congrArg (fun f => overApp f le_rfl x) e
      · exact @Subsingleton.elim _ (hzero T (hi.trans (hU i))
          (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hTS))) _ _
    · refine ⟨φ, inferInstance, fun i j T hi hj x => ?_⟩
      exact @Subsingleton.elim _ (hzero T (hi.trans (hU i)) (Set.disjoint_left.2 fun y hy hyS =>
        h0 ⟨i, y, hi hy, hyS⟩)) _ _
  obtain ⟨ψ, hψ, hψ'⟩ := key
  obtain ⟨f, hf⟩ := exists_overApp_eq_of_cover U hU hcov ψ hψ'
  refine ⟨f, isIso_over_of_bijective f fun T hT => ⟨fun x y h => ?_, fun y => ?_⟩⟩
  · refine (abSheaf M).eq_of_locally_eq' (fun i => T ⊓ U i) T (fun i => homOfLE inf_le_left)
      (fun z hz => ?_) x y fun i => ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hT hz))
      exact Opens.mem_iSup.2 ⟨i, hz, hi⟩
    · have := hψ i
      refine (hbij (ψ i) _ inf_le_right).1 ?_
      exact (hf i _ inf_le_right _).symm.trans (((overApp_map f hT _ inf_le_left x).symm.trans
        ((congrArg _ h).trans (overApp_map f hT _ inf_le_left y))).trans (hf i _ inf_le_right _))
  · choose z hz using fun i => haveI := hψ i
      (hbij (ψ i) _ (inf_le_right : T ⊓ U i ≤ U i)).2
        (N.val.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op y)
    obtain ⟨x, hx, -⟩ := (abSheaf M).existsUnique_gluing' (fun i => T ⊓ U i) T
      (fun i => homOfLE inf_le_left) (fun z hz => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hT hz))
        exact Opens.mem_iSup.2 ⟨i, hz, hi⟩) z fun i j => by
      have := hψ i
      refine (hbij (ψ i) _ (inf_le_left.trans inf_le_right)).1 ?_
      refine (overApp_map (ψ i) inf_le_right _ inf_le_left (z i)).symm.trans ?_
      rw [hz i]
      refine (res_res N (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op
        (homOfLE (inf_le_left : (T ⊓ U i) ⊓ (T ⊓ U j) ≤ T ⊓ U i)).op
        (homOfLE (inf_le_left : T ⊓ U j ≤ T)).op
        (homOfLE (inf_le_right : (T ⊓ U i) ⊓ (T ⊓ U j) ≤ T ⊓ U j)).op y).trans ?_
      refine (congrArg _ (hz j).symm).trans
        ((overApp_map (ψ j) inf_le_right (inf_le_right.trans inf_le_right) inf_le_right (z j)).trans
          (hψ' i j _ _ _ _).symm)
    refine ⟨x, (abSheaf N).eq_of_locally_eq' (fun i => T ⊓ U i) T (fun i => homOfLE inf_le_left)
      (fun z hz => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hT hz))
        exact Opens.mem_iSup.2 ⟨i, hz, hi⟩) _ _ fun i => ?_⟩
    refine (overApp_map f hT (inf_le_left.trans hT) inf_le_left x).trans ?_
    rw [show M.val.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op x = z i from hx i]
    exact (hf i _ inf_le_right (z i)).trans (hz i)

end SheafOfModules
