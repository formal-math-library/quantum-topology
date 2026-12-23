import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.GapLegs
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Middle
import Canon.Lemmas.InfinityCat.KanExtension.LaterCopy

/-!
# Families on the maps that keep the gap

A family on the maps over the interval that keep the gap is determined by the two algebras at the
ends and by its value at the identity of the interval, and this value can be chosen freely: the
families form a trivial fibration over the objects with first coordinate `[1]`.

## Main results

* `Checks.MoritaMapping.hasLiftingProperty_shapeValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat
open InfinityCat.KanExtension (AwayFrom addLeg chainsIn opClass exists_extension_of_awayFrom)

noncomputable section

namespace Checks.MoritaMapping

/-- The maps that keep the gap, over the interval. -/
abbrev gapProj : nerve Gap.{u} ⟶ interval.{u} := nerveMap (wideSubcategoryInclusion gapMaps.{u})

/-- The inert maps that keep the gap. -/
abbrev gapEdges : Set ((nerve Gap.{u}) _⦋1⦌) := {e | gapProj.app _ e ∈ inertEdges.{u}}

theorem gapProj_gapMiddle : gapProj.app (op ⦋0⦌) (nerveEquiv.symm gapMiddle.{u}) = middle :=
  ComposableArrows.ext₀ rfl

/-- A chain of objects without maps to the identity of the interval lies at one end. -/
theorem exists_mem_endPart {d : SimplexCategoryᵒᵖ} {x : (nerve Gap.{u}).obj d}
    (hx : x ∈ (chainsIn (opClass (AwayFrom gapMiddle.{u}))).obj d) :
    ∃ v, x ∈ (endPart gapProj.{u} v).obj d := by
  have h₀ := (isEnd_iff_isEmpty ((x : ComposableArrows Gap.{u} d.unop.len).obj 0)).2 (hx 0)
  have h : gapProj.app d x ∈ intervalEnds.obj d :=
    mem_intervalEnds_of_first (n := d.unop.len) (by
      refine (congrArg (fun z => z ∈ intervalEnds.{u}.obj (op ⦋0⦌)) ?_).mp h₀
      exact ComposableArrows.ext₀ rfl)
  obtain ⟨v, y, hy⟩ := mem_intervalEnds_iff.1 h
  exact ⟨v, y, hy⟩

/-- The objects at the ends of the interval are those without maps to its identity. -/
theorem iSup_endPart_gapProj :
    ⨆ v : Fin 2, endPart gapProj.{u} v = chainsIn (opClass (AwayFrom gapMiddle.{u})) := by
  refine le_antisymm (iSup_le fun v => ?_) fun d x hx => ?_
  · rintro d x ⟨y, hy⟩ i
    refine (isEnd_iff_isEmpty _).1 (mem_intervalEnds_iff.2
      ⟨v, nerveEquiv.symm ((y : ComposableArrows _ _).obj i), ComposableArrows.ext₀ ?_⟩)
    exact Functor.congr_obj hy i
  · obtain ⟨v, hv⟩ := exists_mem_endPart hx
    exact le_iSup (fun v : Fin 2 => endPart gapProj.{u} v) v d hv

/-- The legs are inert. -/
theorem mk₁_addLeg_mem_gapEdges {x : Gap.{u}} (g : x ⟶ gapMiddle) (i : Option (Fin 2)) :
    ComposableArrows.mk₁ (addLeg g (endLeg g) i) ∈ gapEdges.{u} :=
  show DeltaN.IsInert (addLeg g (endLeg g) i).hom.unop.left from
    (isInert_iff _).2 fun n hn => by
      rw [value_addLeg g i hn, value_addLeg g i (Nat.zero_le _), Nat.add_zero]

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- **The families on the maps that keep the gap form a trivial fibration over their values at the
identity of the interval.** -/
theorem hasLiftingProperty_shapeValue (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasLiftingProperty i (shapeValue p A B gapEdges gapProj_gapMiddle.{u}) := by
  have hfib := hp.isCoCartesianFibration
  suffices h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeValue p A B gapEdges gapProj_gapMiddle.{u}) from
    h i (MorphismProperty.monomorphisms.infer_property _)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  let τ' : Δ[n] ⟶ NDelta.{u} m := τ ≫ middlePart.proj p
  let y : Δ[n] ⟶ C := τ ≫ pullback.fst _ _
  have hσ : σ ≫ shapeFamilies.proj p A B gapProj gapEdges = ∂Δ[n].ι ≫ τ' := by
    rw [← shapeValue_proj gapProj_gapMiddle, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨G₀, hG₀p, hG₀R, hG₀v, hext⟩ := exists_extension_of_shapeMap hA.1 hB.1 ∂Δ[n] σ τ' hσ
  have hU : shapeBoundary gapProj.{u} (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) =
      (chainsIn (opClass (AwayFrom gapMiddle.{u}))).unionProd ∂Δ[n] := by
    rw [shapeBoundary_eq_unionProd, iSup_endPart_gapProj]
  let w : nerve Gap.{u} ⊗ Δ[n] ⟶ NDelta.{u} (m + 1) := (gapProj ⊗ₘ τ') ≫ intervalBase.{u} m
  have hw (t : (Δ[n] : SSet.{u}) _⦋0⦌) : lift (𝟙 _) (SSet.const t) ≫ w =
      lift gapProj (SSet.const (τ'.app _ t)) ≫ intervalBase.{u} m := by
    rw [← Category.assoc, lift_map, Category.id_comp, SSet.const_comp]
  let f : ((chainsIn (opClass (AwayFrom gapMiddle.{u}))).unionProd ∂Δ[n] : SSet.{u}) ⟶ C :=
    Subcomplex.homOfLE hU.ge ≫ G₀
  have hf : f ≫ p = Subcomplex.ι _ ≫ w := by
    rw [Category.assoc, hG₀p]
    rfl
  have hyp : y ≫ p = lift (SSet.const (nerveEquiv.symm gapMiddle.{u})) (𝟙 _) ≫ w := by
    have hc : (SSet.const (nerveEquiv.symm gapMiddle.{u}) : Δ[n] ⟶ nerve Gap.{u}) ≫ gapProj =
        SSet.const middle := (SSet.const_comp _ _).trans (congrArg SSet.const gapProj_gapMiddle)
    have hy : y ≫ p = τ' ≫ middleBase.{u} m := by
      rw [Category.assoc, pullback.condition, Category.assoc]
    rw [hy, middleBase, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
      ← Category.assoc, lift_map, Category.id_comp, hc]
  have hσy : ∂Δ[n].ι ≫ y =
      lift (SSet.const (nerveEquiv.symm gapMiddle.{u})) (𝟙 _) ≫ shapeMap σ := by
    rw [← shapeValue_fst gapProj_gapMiddle σ, ← Category.assoc, ← sq.w, Category.assoc]
  have hfM (x : Gap.{u}) (g : x ⟶ gapMiddle) (i : Option (Fin 2)) (t : (Δ[n] : SSet.{u}) _⦋0⦌)
      (ht) : IsCoCartesianEdge p (f.app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ (addLeg g (endLeg g) i),
        (Δ[n] : SSet.{u}).σ 0 t), ht⟩) := by
    have ht' : (Δ[n] : SSet.{u}).σ 0 t ∈ ∂Δ[n].obj (op ⦋1⦌) :=
      ((Subcomplex.mem_unionProd_iff _ _ _).1 ht).resolve_right fun h => (h 0).elim g
    have ht₀ : t ∈ ∂Δ[n].obj (op ⦋0⦌) := by
      have h := ∂Δ[n].map (SimplexCategory.δ 0).op ht'
      exact (congrArg (· ∈ ∂Δ[n].obj (op ⦋0⦌)) (δ_comp_σ_self_apply (i := 0) t)).mp h
    exact (congrArg (IsCoCartesianEdge p) (hG₀R (op ⦋1⦌) (_, _) ht')).mpr
      (isCoCartesianEdge_shapeMap σ (mk₁_addLeg_mem_gapEdges g i) ⟨t, ht₀⟩)
  have hyf (d) (t : (Δ[n] : SSet.{u}).obj d) (ht) : y.app d t = f.app d
      ⟨((SSet.const (nerveEquiv.symm gapMiddle.{u}) : Δ[n] ⟶ nerve Gap.{u}).app d t, t), ht⟩ := by
    have ht' : t ∈ ∂Δ[n].obj d :=
      ((Subcomplex.mem_unionProd_iff _ _ _).1 ht).resolve_right fun h => (h 0).elim (𝟙 _)
    exact (congrArg (fun φ => φ.app d ⟨t, ht'⟩) hσy).trans (hG₀R d (_, _) ht').symm
  obtain ⟨F, hFf, hFy, hFp, hFM⟩ := exists_extension_of_awayFrom hfib
    (fun x : Gap.{u} => inferInstance) (fun x g => areLegs_endLeg g)
    (fun t x g => by rw [hw]; exact splitFibre_addLeg hp _ g) f hf hfM y hyp hyf
  have hFG : (shapeBoundary gapProj ∂Δ[n]).ι ≫ F = G₀ := by
    ext d ⟨x, hx⟩
    exact congrArg (fun φ => φ.app d ⟨x, hU.le d hx⟩) hFf
  have hval (t : (Δ[n] : SSet.{u}) _⦋0⦌) (e : (nerve Gap.{u}) _⦋1⦌) :
      (lift (𝟙 _) (SSet.const t) ≫ F).app (op ⦋1⦌) e =
        F.app (op ⦋1⦌) (e, (Δ[n] : SSet.{u}).σ 0 t) :=
    congrArg (fun z => F.app (op ⦋1⦌) (e, z)) (const_app_one t e)
  obtain ⟨s, hs, hsσ, hsτ⟩ := hext F hFG hFp fun e he t _ => by
    rw [← hval]
    obtain ⟨x, x', k, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine isCoCartesianEdge_of_legs (F := lift (𝟙 _) (SSet.const t) ≫ F)
      (fun g i => (congrArg (IsCoCartesianEdge p) (hval t _)).mpr (hFM _ g i t))
      (fun {x x'} k hx hk => ?_) hp (t := τ'.app _ t) (by rw [Category.assoc, hFp, hw]) k he
    obtain ⟨v, hv⟩ := exists_mem_endPart (d := op ⦋1⦌) (x := ComposableArrows.mk₁ k) fun i =>
      (isEnd_iff_isEmpty _).1 (by
        fin_cases i
        exacts [hx, hx.of_hom k.hom])
    have hmem : (ComposableArrows.mk₁ k, (Δ[n] : SSet.{u}).σ 0 t) ∈
        (shapeBoundary gapProj ∂Δ[n]).obj (op ⦋1⦌) := mem_shapeBoundary_iff.2 (Or.inr ⟨v, hv⟩)
    have ht : NDelta.IsInertEdge (τ'.app (op ⦋1⦌) ((Δ[n] : SSet.{u}).σ 0 t)) := by
      rw [σ_naturality_apply]
      exact isInertEdge_degenerate _ _
    exact (congrArg (IsCoCartesianEdge p) ((hval t _).trans
      ((congrArg (fun φ => φ.app (op ⦋1⦌) ⟨_, hmem⟩) hFG).trans
        (hG₀v v (op ⦋1⦌) (⟨_, hv⟩, (Δ[n] : SSet.{u}).σ 0 t) hmem)))).mpr
          (isCoCartesianEdge_ends hA hB v hk ht)
  refine ⟨⟨⟨s, hsσ, pullback.hom_ext ?_ ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((shapeValue_fst gapProj_gapMiddle s).trans
      ((congrArg (lift _ (𝟙 _) ≫ ·) hs).trans hFy))
  · rw [Category.assoc]
    exact (congrArg (s ≫ ·) (shapeValue_proj gapProj_gapMiddle)).trans hsτ

end Checks.MoritaMapping

end
