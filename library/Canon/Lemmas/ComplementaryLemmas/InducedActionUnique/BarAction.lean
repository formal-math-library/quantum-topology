/-
Base changes of an infinity-category with an action that leaves the base as it is.
-/
import Canon.Lemmas.ComplementaryLemmas.InducedActionUnique.VerticalTransport
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Actions on a base change

Let `X` be left tensored over `B` and have an isofibration to `A` such that the action leaves the
image in `A` as it is.  Then the base change of `X` along an isofibration `N ⟶ A` is left tensored
over `B`: the action on pairs is `b ⊗ (x, n) = (b ⊗ x, n)`.

## Main results

* `ComplementaryLemmas.InducedActionUnique.isLeftTensored_of_isPullback`: the base change is left tensored.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace ComplementaryLemmas.InducedActionUnique

variable {X A N W : SSet.{u}} {π : X ⟶ NDelta.{u} 1} {π' : W ⟶ NDelta.{u} 1} {ρ : X ⟶ A}
  {l : N ⟶ A} {a : W ⟶ X} {n : W ⟶ N}

/-- A pair of a coCartesian edge and an invertible edge is coCartesian. -/
theorem isCoCartesianEdge_of_isPullback (hl : InfinityCat.IsIsofibration l)
    (sq : IsPullback a n ρ l) (ha : a ≫ π = π') {w : W _⦋1⦌}
    (h₁ : IsCoCartesianEdge π (a.app _ w)) (h₂ : N.IsInvertibleEdge (n.app _ w)) :
    IsCoCartesianEdge π' w := by
  have := hl.2.1
  rw [← ha]
  exact (IsCoCartesianEdge.of_isPullback sq.flip
    (isCoCartesianEdge_of_isInvertibleEdge hl.2.2.1 (Edge.mk' _) h₂)).comp_of_app h₁

/-- An edge of `N(Δᵒᵖ)` has a lift to the base change that is coCartesian there and in `X`. -/
theorem exists_isCoCartesianEdge_of_isPullback (hπ : IsCoCartesianFibration π)
    (hρ : InfinityCat.IsIsofibration ρ) (hl : InfinityCat.IsIsofibration l)
    (h : ∀ e : X _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (ρ.app _ e)))
    (sq : IsPullback a n ρ l) (ha : a ≫ π = π') (x : W _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = π'.app _ x) :
    ∃ w : W _⦋1⦌, W.δ 1 w = x ∧ π'.app _ w = f ∧
      IsCoCartesianEdge π' w ∧ IsCoCartesianEdge π (a.app _ w) := by
  subst ha
  obtain ⟨e, he, hef, hc, heρ⟩ := exists_isCoCartesianEdge_over_id hπ hρ h (a.app _ x) f hf
  obtain ⟨w, hwa, hwn⟩ := exists_app_of_isPullback sq e (N.σ 0 (n.app _ x)) (by
    rw [heρ, σ_naturality_apply]
    exact congrArg (fun φ => A.σ 0 (φ.app _ x)) sq.w)
  refine ⟨w, app_ext_of_isPullback sq ?_ ?_, ?_, isCoCartesianEdge_of_isPullback hl sq rfl
    (hwa.symm ▸ hc) (hwn.symm ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩), hwa.symm ▸ hc⟩
  · rw [δ_naturality_apply, hwa, he]
  · rw [δ_naturality_apply, hwn]
    exact δ_comp_σ_succ_apply 0 _
  · exact (congrArg (π.app _) hwa).trans hef

/-- **Transport in the base change** can be chosen to be transport in `X` together with the identity
of the part in `N`. -/
theorem exists_isAssociatedFunctor_of_isPullback (hπ : IsCoCartesianFibration π)
    (hρ : InfinityCat.IsIsofibration ρ) (hl : InfinityCat.IsIsofibration l)
    (h : ∀ e : X _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (ρ.app _ e)))
    (sq : IsPullback a n ρ l) (ha : a ≫ π = π') {i j : (NDelta.{u} 1) _⦋0⦌} (f : Edge i j) :
    ∃ (F : (fibre π i : SSet.{u}) ⟶ fibre π j) (G : (fibre π' i : SSet.{u}) ⟶ fibre π' j),
      IsAssociatedFunctor π f F ∧ IsAssociatedFunctor π' f G ∧
        F ≫ (fibre π j).ι ≫ ρ = (fibre π i).ι ≫ ρ ∧
        G ≫ fibreMap a ha j = fibreMap a ha i ≫ F ∧
        G ≫ (fibre π' j).ι ≫ n = (fibre π' i).ι ≫ n := by
  obtain ⟨H, F, hH, hHρ, H₀, H₁⟩ := exists_isCoCartesianTransformation_over_id hπ hρ h f
  have hm : fibreMap a ha i ≫ (fibre π i).ι = (fibre π' i).ι ≫ a := Subcomplex.lift_ι _ _
  let K : (fibre π' i : SSet.{u}) ⊗ Δ[1] ⟶ W := sq.lift (fibreMap a ha i ▷ Δ[1] ≫ H)
    (fst _ _ ≫ (fibre π' i).ι ≫ n) (by
      rw [Category.assoc, hHρ, whiskerRight_fst_assoc, reassoc_of% hm, sq.w]
      simp only [Category.assoc])
  have hKa : K ≫ a = fibreMap a ha i ▷ Δ[1] ≫ H := sq.lift_fst _ _ _
  have hKn : K ≫ n = fst _ _ ≫ (fibre π' i).ι ≫ n := sq.lift_snd _ _ _
  have hK : K ≫ π' = snd _ _ ≫ yonedaEquiv.symm f.edge :=
    (congrArg (K ≫ ·) ha.symm).trans
      (by rw [reassoc_of% hKa, hH.1, whiskerRight_snd_assoc])
  let G : (fibre π' i : SSet.{u}) ⟶ fibre π' j :=
    Subcomplex.lift (ι₁ ≫ K) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hK, ι₁_snd_yonedaEquiv_symm, f.tgt_eq]))
  have hG : G ≫ (fibre π' j).ι = ι₁ ≫ K := Subcomplex.lift_ι _ _
  have hF : F ≫ (fibre π j).ι ≫ ρ = (fibre π i).ι ≫ ρ := by
    rw [← reassoc_of% H₁, hHρ, ι₁_fst_assoc]
  refine ⟨F, G, ⟨H, hH, H₀, H₁⟩, ⟨K, ⟨hK, fun k => ?_⟩, sq.hom_ext ?_ ?_, hG.symm⟩, hF, ?_, ?_⟩
  · refine isCoCartesianEdge_of_isPullback hl sq ha ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hKa, lift_whiskerRight_assoc, const_comp]
      exact hH.2 _
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hKn, lift_fst_assoc, const_comp,
        yonedaEquiv_const_one]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  · rw [Category.assoc, hKa, ι₀_comp_assoc, H₀, hm]
  · rw [Category.assoc, hKn, ι₀_fst_assoc]
  · refine (cancel_mono (fibre π j).ι).1 ?_
    rw [Category.assoc, Category.assoc, ← H₁, fibreMap, Subcomplex.lift_ι, reassoc_of% hG, hKa,
      ι₁_comp_assoc]
  · rw [reassoc_of% hG, hKn, ι₁_fst_assoc]

/-- **A base change of an infinity-category with an action** that leaves the image in `A` as it is
has an action. -/
theorem isLeftTensored_of_isPullback {B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {s : X ⟶ B}
    (hs : IsLeftTensored q s) (hρ : InfinityCat.IsIsofibration ρ)
    (hl : InfinityCat.IsIsofibration l)
    (h : ∀ e : X _⦋1⦌, IsCoCartesianEdge (s ≫ q) e → IsInvertibleEdge (Edge.mk' (ρ.app _ e)))
    (sq : IsPullback a n ρ l) : IsLeftTensored q (a ≫ s) := by
  have hq := hs.isCoCartesianFibration
  have := hs.isIsofibration.1
  have hw := (Category.assoc a s q).symm
  have ha : InfinityCat.IsIsofibration a := hl.of_isPullback sq.flip
  have hi : InnerFibration ((a ≫ s) ≫ q) := by
    rw [Category.assoc]
    exact ⟨innerFibrations.comp_mem _ _ ha.2.2.1.mem hq.1.mem⟩
  have hc : IsCoCartesianFibration ((a ≫ s) ≫ q) := ⟨hi, fun x f hf =>
    have ⟨w, h₁, h₂, h₃, _⟩ := exists_isCoCartesianEdge_of_isPullback hq hρ hl h sq hw x f hf
    ⟨w, h₁, h₂, h₃⟩⟩
  refine ⟨hs.isDeltaMonoidal, LanglandsTheory.isIsofibration_comp ha hs.isIsofibration, hc,
    fun e he => ?_, fun k => ?_⟩
  · obtain ⟨w, h₁, h₂, h₃, h₄⟩ := exists_isCoCartesianEdge_of_isPullback hq hρ hl h sq hw
      (W.δ 1 e) (((a ≫ s) ≫ q).app _ e) (δ_naturality_apply _ 1 e).symm
    exact isCoCartesianEdge_app_of_same_source hc hs.isDeltaMonoidal.isCoCartesianFibration.1 he h₃
      h₁.symm h₂ (hs.isCoCartesianEdge_map _ h₄)
  · obtain ⟨F, G, hF, hG, hFρ, hGa, hGn⟩ := exists_isAssociatedFunctor_of_isPullback hq hρ hl h sq
      hw (NDelta.lastVertexEdge k)
    obtain ⟨F', hF', hE⟩ := hs.segal k
    have sq' : ∀ i, IsPullback ((fibre ((a ≫ s) ≫ q) i).ι ≫ n)
        (fibreMap a hw i) l ((fibre (s ≫ q) i).ι ≫ ρ) := fun i =>
      (isPullback_fibreMap_ι a hw i).paste_horiz sq.flip
    refine ⟨G, hG, LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hl
        (hE.of_areNaturallyEquivalent ((hF'.areNaturallyEquivalent hq rfl hF).lift _))
        (snd _ _ ≫ (fibre (s ≫ q) _).ι ≫ ρ))
      (sq' _) ((isPullback_snd_whiskerLeft _ _).paste_horiz (sq' _)) ?_ _ ?_ ?_⟩
    · rw [lift_snd_assoc, hFρ]
    · rw [lift_snd_assoc, hGn]
    · rw [lift_whiskerLeft, hGa, comp_lift]
      congr 1

end ComplementaryLemmas.InducedActionUnique
