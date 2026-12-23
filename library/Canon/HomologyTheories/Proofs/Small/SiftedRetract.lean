/-
Small sifted parts of sifted simplicial sets.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal

/-!
# Small sifted parts

A simplicial set that is a retract of a sifted one by a cofinal section is sifted.  A full
subcomplex of a quasicategory with a vertex equivalent to every vertex has a retraction which is
the identity on it, so it is sifted when the quasicategory is, and small when its simplices are.
So a finite product of sifted simplicial sets with small parts of this kind has a small sifted
part.

## Main results

* `HomologyTheories.isSifted_of_isSifted_o`
* `HomologyTheories.isSifted_o_of_retract`
* `HomologyTheories.exists_retraction_fullSubcomplex`
* `HomologyTheories.exists_small_sifted_rightAnodyne_pi`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace HomologyTheories

open SSet

variable {K L : SSet.{u}}

/-- A sifted simplicial set has a diagonal that is cofinal for the mapping spaces over it. -/
theorem isSifted_of_isSifted_o (hK : IsSifted_o K) : InfinityCat.IsSifted K := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hK.2.exists_factorisation
  exact ⟨hK.1, InfinityCat.isCofinal_of_rightAnodyne_factorisation hi ht htq hiq⟩

/-- A retract of a sifted simplicial set along a cofinal section is sifted. -/
theorem isSifted_o_of_retract (i : K ⟶ L) (r : L ⟶ K) (hir : i ≫ r = 𝟙 K)
    (hi : SSet.IsCofinal i) (hL : IsSifted_o L) : IsSifted_o K := by
  have hr : SSet.IsCofinal r :=
    hi.of_comp (hir ▸ isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))
  refine ⟨hL.1.map fun v ↦ r.app _ v, hr.of_comp ?_⟩
  rw [show r ≫ lift (𝟙 K) (𝟙 K) = lift (𝟙 L) (𝟙 L) ≫ (r ⊗ₘ r) from
    SSet.hom_ext fun _ ↦ rfl]
  exact hL.2.comp (hr.tensorHom hr)

/-- A simplicial subset together with all the vertices and their degeneracies. -/
def withVertices (S : K.Subcomplex) : K.Subcomplex where
  obj m := {σ | σ ∈ S.obj m ∨ ∃ v, σ = K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v}
  map g _ hσ := hσ.imp (fun h ↦ S.map g h) fun ⟨v, hv⟩ ↦ ⟨v, hv ▸ map_degenerate_vertex g v⟩

/-- Every vertex lies among a simplicial subset and all the vertices. -/
theorem mem_withVertices (S : K.Subcomplex) (v : K _⦋0⦌) :
    v ∈ (withVertices S).obj (op ⦋0⦌) :=
  Or.inr ⟨v, by
    rw [show SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]⟩

/-- If every vertex is joined by an equivalence to one with a property, these equivalences form
an invertible homotopy of the inclusion of the vertices and the simplices on the property, constant
on these simplices and ending at vertices with the property. -/
theorem exists_homotopy_withVertices [Quasicategory K] {P : K _⦋0⦌ → Prop}
    (hP : ∀ v, ∃ (w : K _⦋0⦌) (e : Edge v w), P w ∧ IsEquivalenceEdge_o e) :
    ∃ h : (Δ[1] : SSet.{u}) ⊗ (withVertices (K.fullSubcomplex_o P) : SSet.{u}) ⟶ K,
      IsPointwiseInvertible h ∧ atTime 0 _ ≫ h = (withVertices (K.fullSubcomplex_o P)).ι ∧
      (∀ m (σ : (withVertices (K.fullSubcomplex_o P) : SSet.{u}).obj m),
        σ.1 ∈ (K.fullSubcomplex_o P).obj m → (atTime 1 _ ≫ h).app m σ = σ.1) ∧
      ∀ v, P ((atTime 1 _ ≫ h).app _ v) := by
  classical
  let S := K.fullSubcomplex_o P
  choose w e hw he using hP
  let deg : ∀ (m : SimplexCategoryᵒᵖ), K _⦋0⦌ → K.obj m := fun m v ↦
    K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v
  have hfst : ∀ m (v : K _⦋0⦌),
      K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op (deg m v) = v := fun m v ↦
    (map_degenerate_vertex (a := m) (b := op ⦋0⦌) _ v).trans
      ((congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) v) (Subsingleton.elim _ (𝟙 _))).trans
        (K.map_id_apply _ _))
  have hdeg : ∀ {m v}, P v → deg m v ∈ S.obj m := fun h ↦
    S.map _ (mem_fullSubcomplex_of_prop h)
  let f : ∀ v, (Δ[1] : SSet.{u}) ⟶ K := fun v ↦ yonedaEquiv.symm (e v).edge
  let val : ∀ (m : SimplexCategoryᵒᵖ), (Δ[1] : SSet.{u}).obj m → K.obj m → K.obj m :=
    fun m t σ ↦ if σ ∈ S.obj m then σ
      else (f (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op σ)).app m t
  have hout : ∀ {m t v}, ¬ P v → val m t (deg m v) = (f v).app m t := fun {m t v} h ↦
    (if_neg fun h' ↦ h (hfst m v ▸ h' 0)).trans (congrArg (fun x ↦ (f x).app m t) (hfst m v))
  have hend : ∀ v (j : Fin 2), (f v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (e v).edge := fun v j ↦
    yonedaEquiv_symm_app_objEquiv_symm _ _
  refine ⟨
    { app := fun m ↦ ↾fun p ↦ val m p.1 p.2.1
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, σ, hσ⟩ ↦ by
        change val m' ((Δ[1] : SSet.{u}).map g t) (K.map g σ) = K.map g (val m t σ)
        by_cases hS : σ ∈ S.obj m
        · rw [show val m t σ = σ from if_pos hS,
            show val m' _ (K.map g σ) = _ from if_pos (S.map g hS)]
        · obtain ⟨v, rfl⟩ := hσ.resolve_left hS
          rw [map_degenerate_vertex, hout fun h ↦ hS (hdeg h), hout fun h ↦ hS (hdeg h)]
          exact NatTrans.naturality_apply (f v) g t }, ?_, ?_, fun m σ hσ ↦ if_pos hσ, ?_⟩
  · intro c
    have hσ : K.σ 0 c.1 = deg (op ⦋1⦌) c.1 :=
      congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) c.1) (Subsingleton.elim _ _)
    by_cases hS : P c.1
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' (K.σ 0 c.1))
        (if_pos (show K.σ 0 c.1 ∈ S.obj _ by rw [hσ]; exact hdeg hS)).symm (isEquivalenceEdge_σ _)
    · refine isEquivalenceEdge_of_edge_eq (e := e c.1) (Eq.symm ?_) (he c.1)
      exact (congrArg (val _ _) hσ).trans ((hout hS).trans
        ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans (K.map_id_apply _ _)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, hσ⟩ ↦ ?_
    change val m ((Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)) σ = σ
    by_cases hS : σ ∈ S.obj m
    · exact if_pos hS
    · obtain ⟨v, rfl⟩ := hσ.resolve_left hS
      rw [hout fun h ↦ hS (hdeg h), NatTrans.naturality_apply (f v), hend,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
          ext i; fin_cases i; rfl]
      exact congrArg (deg m) (e v).src_eq
  · intro c
    change P (val (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 1)) c.1)
    by_cases hS : P c.1
    · rw [show val (op ⦋0⦌) _ c.1 = c.1 from if_pos (mem_fullSubcomplex_of_prop hS)]
      exact hS
    · rw [show val (op ⦋0⦌) _ c.1 = _ from if_neg fun h ↦ hS (prop_of_mem_fullSubcomplex h),
        NatTrans.naturality_apply (f _), hend,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i; rfl,
        show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      have key : ∀ v, v = c.1 → P (K.map (SimplexCategory.δ (0 : Fin 2)).op (e v).edge) := by
        rintro _ rfl
        exact (congrArg P (e c.1).tgt_eq).mpr (hw c.1)
      exact (congrArg P (K.map_id_apply _ _)).mpr (key _ (K.map_id_apply _ c.1))

/-- A full subcomplex of a quasicategory with a vertex equivalent to every vertex is a retract:
the invertible homotopy on the vertices extends from the identity. -/
theorem exists_retraction_fullSubcomplex [Quasicategory K] {P : K _⦋0⦌ → Prop}
    (hP : ∀ v, ∃ (w : K _⦋0⦌) (e : Edge v w), P w ∧ IsEquivalenceEdge_o e) :
    ∃ r : K ⟶ (K.fullSubcomplex_o P : SSet.{u}), (K.fullSubcomplex_o P).ι ≫ r = 𝟙 _ := by
  obtain ⟨h, hh, h₀, hS, hP'⟩ := exists_homotopy_withVertices hP
  obtain ⟨F, hF, -⟩ := exists_extension_of_homotopy_o hasEquivalenceHornFillers _
    (atTime 1 _ ≫ h) (𝟙 K) h hh (h₀.trans (Category.comp_id _).symm) rfl
  have hFC : ∀ m σ (hσ : σ ∈ (withVertices (K.fullSubcomplex_o P)).obj m),
      F.app m σ = (atTime 1 _ ≫ h).app m ⟨σ, hσ⟩ := fun m σ hσ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hF m) ⟨σ, hσ⟩
  refine ⟨Subfunctor.lift F ?_, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun ⟨σ, hσ⟩ ↦ Subtype.ext ((hFC m σ (Or.inl hσ)).trans (hS m ⟨σ, Or.inl hσ⟩ hσ))⟩
  rintro m - ⟨σ, rfl⟩ i
  rw [← NatTrans.naturality_apply F, hFC _ _ (mem_withVertices _ _)]
  exact hP' _

/-- A product of finitely many sifted simplicial sets, each with a small part that is a retract
along a right anodyne inclusion, has a small sifted part with right anodyne inclusion. -/
theorem exists_small_sifted_rightAnodyne_pi {k : ℕ} (L : Fin k → SSet.{u + 1})
    (hL : ∀ j, IsSifted_o (L j))
    (hK : ∀ j, ∃ (K : SSet.{u + 1}) (i : K ⟶ L j) (r : L j ⟶ K),
      (∀ m, Small.{u} (K.obj m)) ∧ rightAnodyne i ∧ i ≫ r = 𝟙 K) :
    ∃ (K' : SSet.{u + 1}) (i : K' ⟶ ∏ᶜ L), (∀ m, Small.{u} (K'.obj m)) ∧
      InfinityCat.IsSifted K' ∧ IsSifted_o K' ∧ rightAnodyne i := by
  choose K i r hsmall hi hr using hK
  have h : IsSifted_o (∏ᶜ K) :=
    IsSifted_o.pi _ fun j ↦
      isSifted_o_of_retract (i j) (r j) (hr j) (isCofinal_of_rightAnodyne (hi j)) (hL j)
  refine ⟨∏ᶜ K, Limits.Pi.map i, fun m ↦ ?_, isSifted_of_isSifted_o h, h,
    rightAnodyne_piMap i hi⟩
  have := fun j ↦ hsmall j m
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | mk m => ?_
  exact small_of_injective (f := fun z j ↦ (Pi.π K j).app (op ⦋m⦌) z) fun z z' e ↦
    InfinityCat.pi_obj_ext _ _ _ fun j ↦ congrFun e j

end HomologyTheories
