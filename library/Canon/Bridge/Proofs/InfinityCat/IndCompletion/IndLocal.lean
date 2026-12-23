import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CommaCocones
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.OrthTransfer
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableIso
import Canon.Lemmas.InfinityCat.LocalObjects.CoconeEdges
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.SmallModelSubcomplex
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.SSet.FiniteShapes

/-!
# Ind-objects as local presheaves

Let `C` be a small infinity-category with finite colimits and `j` a Yoneda embedding.  A finite
colimit cocone in `C` gives an edge of presheaves from the colimit of its image to the image of
its vertex.  Both ends of these edges are compact, so the presheaves local for them are closed
under filtered colimits, and they contain the representable ones as `j` is fully faithful.
Conversely a local presheaf has a filtered slice, so the Ind-objects are exactly the local
presheaves of a small set of edges with compact ends.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4 and proof of Theorem 5.5.1.1.

## Main results

* `InfinityCat.exists_localSubcategory_eq_indCategory`: the set of edges.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityFoundations (IsYonedaEmbedding)
open scoped Cardinal

noncomputable section

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- **Ind-objects are local presheaves.** -/
theorem exists_localSubcategory_eq_indCategory (hC : SSet.HasFiniteColimits C) :
    ∃ S : Set ((presheaves.{w} C) _⦋1⦌), Small.{w} S ∧
      (∀ s ∈ S, ∀ v : (Δ[1] : SSet.{w + 1}) _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀
        ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) v)) ∧
      indCategory C ℵ₀ Cardinal.isRegular_aleph0 = localSubcategory S := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  let P := presheaves.{w} C
  have : Quasicategory P := inferInstanceAs (Quasicategory (presheaves.{w} C))
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  have hff : IsFullyFaithful j := InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hj
  have hcptj : ∀ c, SSet.IsCardinalCompact.{w} ℵ₀ (j.app (op ⦋0⦌) c) := fun c =>
    isCardinalCompact_app_of_isYonedaEmbedding hj le_rfl c
  obtain ⟨ι, T, hT, hTiso⟩ := SSet.exists_small_finiteShapes.{w + 1}
  let Idx := Σ i : ι, Σ c : C _⦋0⦌, {k : T i ⊗ Δ[1] ⟶ C // IsColimitCocone k c}
  have hsmallT : ∀ i d, Small.{w} ((T i).obj d) := fun i d => by
    have := hT i
    exact Countable.toSmall _
  have hsmall : Small.{w} Idx := by
    have : Small.{w} (C _⦋0⦌) := inferInstance
    have (i : ι) (c : C _⦋0⦌) : Small.{w} {k : T i ⊗ Δ[1] ⟶ C // IsColimitCocone k c} := by
      have : ∀ d, Small.{w} ((T i ⊗ Δ[1] : SSet.{w + 1}).obj d) := fun d =>
        small_obj_tensor (hsmallT i) (small_obj_stdSimplex 1) d
      exact small_of_injective
        (f := fun k d x => k.1.app d x) fun k k' h => Subtype.ext (SSet.hom_ext fun d =>
          ConcreteCategory.hom_ext _ _ fun x => congrFun (congrFun h d) x)
    infer_instance
  have hx : ∀ i : Idx, ι₁ ≫ i.2.2.1 ≫ j = SSet.const (j.app _ i.2.1) := fun i => by
    rw [reassoc_of% i.2.2.2.1, const_comp]
  choose hc c hhc₀ hhc using fun i : Idx => hasColimitsOfShape_of_hasSmallColimits
    (hasSmallColimits_presheaves C) (hsmallT i.1) (ι₀ ≫ i.2.2.1 ≫ j)
  choose Q v hQ₀ hQ₁ hQb hQv _ using fun i : Idx =>
    exists_comparison (hhc i) (hhc i).1 (hx i) (hhc₀ i).symm
  let S : Set (P _⦋1⦌) := Set.range fun i => (v i).edge
  have hSsmall : Small.{w} S := small_range _
  have hlocal : ∀ z : P _⦋0⦌, IsLocalObject S z ↔ ∀ i : Idx,
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ P))
        (coneDesc (i.2.2.1 ≫ j) (j.app _ i.2.1) (hx i)) (coneBase (T i.1)) := fun z => by
    rw [isLocalObject_iff_isOrth, Set.forall_mem_range]
    refine forall_congr' fun i => ?_
    rw [← hQv i, ← hQ₁ i]
    exact ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_coneBase_iff (Q i) _ (hQb i)
      (hQ₀ i ▸ isOrth_coneBase (hc i) (c i) (hhc i) (hhc i).1 z)).symm
  have hends : ∀ s ∈ S, ∀ e : (Δ[1] : SSet.{w + 1}) _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) e) := by
    rintro _ ⟨i, rfl⟩ e
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    revert r
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [yonedaEquiv_symm_app_zero, (v i).src_eq]
      have := hT i.1
      refine (hhc i).isCardinalCompact Cardinal.isRegular_aleph0
        (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun t => ?_
      rw [hhc₀ i, ← Category.assoc]
      exact hcptj _
    · rw [yonedaEquiv_symm_app_one, (v i).tgt_eq]
      exact hcptj _
  refine ⟨S, hSsmall, hends, ?_⟩
  have hclosed : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P)
      (d : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} ℵ₀ K → SSet.IsColimitCocone d →
        (∀ k : K _⦋0⦌, IsLocalObject S (p.app _ k)) → IsLocalObject S (coconeApex d) :=
    fun K hK p d hfil hd hk => isLocalObject_of_isColimitCocone Cardinal.isRegular_aleph0 hends
      hfil (isColimitCocone_of_sset hd) fun k => by rw [ι₀_coconeCylinder]; exact hk k
  have hrep : ∀ G, presheaves.IsRepresentable G → IsLocalObject S G := fun G hG => by
    obtain ⟨a, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
    obtain ⟨d, hd, rfl⟩ := exists_isColimitCocone_point hg
    have : ∀ n, Subsingleton ((Δ[0] : SSet.{w + 1}).obj n) := fun n =>
      ⟨fun x y => SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine hclosed _ (fun n => inferInstance) _ d (isCardinalFiltered_point _) hd fun _ => ?_
    rw [SSet.const_app_vertex, hlocal]
    intro i
    have hk := i.2.2.2
    rw [← coneDesc_comp i.2.2.1 i.2.1 hk.1 j (hx i)]
    have := mono_coneBase (T i.1)
    exact (isOrth_comp_iff_of_isFullyFaithful hff a _ _).2 (isOrth_coneBase _ _ hk hk.1 a)
  have hmem : ∀ z : P _⦋0⦌, z ∈ (indCategory C ℵ₀ Cardinal.isRegular_aleph0).obj (op ⦋0⦌) ↔
      IsLocalObject S z := fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h := hz (𝟙 _) (IsLocalObject S) hrep hclosed
      rwa [op_id, Functor.map_id_apply] at h
    · refine mem_indCategory_of_isExtendedAt j
        (InfinityFoundations.isRepresentable_app_of_isYonedaEmbedding hj)
        (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj z)
        (isCardinalFiltered_comma_of_cocones j z fun A _ g => ?_)
      obtain ⟨i₀, ⟨e⟩⟩ := hTiso A
      let q : T i₀ ⟶ C := e.inv ≫ g ≫ pullback.fst _ _
      let l := e.inv ≫ g ≫ pullback.snd _ _
      have := hT i₀
      obtain ⟨k, a, hk₀, hk⟩ := hasColimitsOfShape_of_hasFiniteColimits hC (T i₀) q
      let i : Idx := ⟨i₀, a, k, hk⟩
      obtain ⟨g₂⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{w + 1}) (cone (T i₀))
        (altSliceOver (SSet.yonedaEquiv.symm z : Δ[0] ⟶ P))
      obtain ⟨G, hG₁, -, hG⟩ := (hlocal z).1 hz i (⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex)
        (snd _ _ ≫ l) g₂
        (by
          rw [Category.assoc, coneBase_coneDesc]
          refine congrArg (snd _ _ ≫ ·) ?_
          simp only [l, Category.assoc, ← pullback.condition]
          rw [reassoc_of% hk₀]
          simp only [q, i, Category.assoc])
        (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
      let G' : cone (T i₀) ⟶ altSliceOver (SSet.yonedaEquiv.symm z : Δ[0] ⟶ P) :=
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
      have hG'b : coneBase (T i₀) ≫ G' = l := by
        calc coneBase (T i₀) ≫ G'
            = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (Δ[0] : SSet.{w + 1}) ◁
                coneBase (T i₀) ≫ G := by
              rw [← Category.assoc (lift _ _), lift_whiskerLeft, Category.id_comp,
                ← Category.assoc, comp_lift, Category.comp_id]
              congr 1
          _ = l := by rw [hG₁, lift_snd_assoc, Category.id_comp]
      have hG'f : G' ≫ altSliceOver.forget _ = coneDesc (k ≫ j) (j.app _ a) (hx i) := by
        rw [Category.assoc, hG, lift_snd_assoc, Category.id_comp]
      let inl : T i₀ ⊗ Δ[1] ⟶ cone (T i₀) := pushout.inl _ _
      let H : T i₀ ⊗ Δ[1] ⟶ pullback j (altSliceOver.forget (SSet.yonedaEquiv.symm z)) :=
        pullback.lift k (inl ≫ G') (by
          rw [Category.assoc, hG'f, coneDesc, pushout.inl_desc])
      let Y : (Δ[0] : SSet.{w + 1}) ⟶ pullback j (altSliceOver.forget (SSet.yonedaEquiv.symm z)) :=
        pullback.lift (SSet.const a) (conePoint (T i₀) ≫ G') (by
          rw [Category.assoc, hG'f, coneDesc, conePoint, pushout.inr_desc, const_comp])
      have hY : Y = SSet.const (Y.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
        conv_lhs => rw [← Category.id_comp Y, stdSimplex.isTerminalObj₀.hom_ext (𝟙 _)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
      have hpt : ι₁ ≫ H = stdSimplex.isTerminalObj₀.from _ ≫ Y := by
        refine pullback.hom_ext ?_ ?_
        · simp only [H, Y, Category.assoc, pullback.lift_fst, hk.1, comp_const]
        · simp only [H, Y, inl, conePoint, Category.assoc, pullback.lift_snd]
          rw [reassoc_of% pushout.condition]
      refine ⟨Y.app _ (stdSimplex.obj₀Equiv.symm 0), e.hom ▷ Δ[1] ≫ H, ?_, ?_⟩
      · rw [ι₀_comp_assoc]
        refine pullback.hom_ext ?_ ?_
        · simp only [H, Category.assoc, pullback.lift_fst, hk₀]
          simp only [q, e.hom_inv_id_assoc]
        · simp only [H, Category.assoc, pullback.lift_snd]
          have hb : ι₀ ≫ inl ≫ G' = l := by rw [← hG'b, coneBase, Category.assoc]
          rw [hb]
          simp only [l, e.hom_inv_id_assoc]
      · rw [ι₁_comp_assoc, hpt, hY, comp_const, comp_const, ← hY]
  ext n x
  refine ⟨fun h v => (hmem _).1 ((indCategory C ℵ₀ _).map v.op h), fun h v => ?_⟩
  have h' := (hmem _).2 (h v) (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h'

end InfinityCat

end
