/-
The chain maps with the entries of a second move between renumberings are unique.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeEdges
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DottedBigon

/-!
# Uniqueness of the maps of a dressed second move

Let the entries of two chain maps of diagrams be, read on the codes, entries of a second move of
codes between entries of relabellings.  They agree where both new crossings follow the directions,
and the square of the two new crossings fixes the other unit, since only zero kills that entry
followed by the edge.  So the two maps are equal.

## Main result

* `ClarkMorrisonWalker.eq_readChainMap_of_isBigonEntry`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (FormalComparison IsBigonEntry StateHom bigonHom
  dottedMap edgeMap exists_unit_of_isBigonEntry gaussianUnitI mapEntry plainFunctor)
open Canon.LinkHomology (PointColouring ReidemeisterMove ReidemeisterTwoData identityRelabelling)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

variable
  {X Y : OrientedTangleDiagram []} {E : Canon.LinkDiagram}
  (M : ReidemeisterTwoData X.linkCode E) (N : E.Relabelling Y.linkCode)

/-- The entries are, read on the codes, those of the move between the relabellings. -/
def HasBigonReadEntries (φ : recordComplex GaussianInt gaussianI X ⟶
    recordComplex GaussianInt gaussianI Y) : Prop :=
  ∀ s t, ∃ y, IsBigonEntry GaussianInt gaussianUnitI M (X.toCode.1.stateFinset s)
      ((Y.toCode.1.stateFinset t).image N.crossing.symm) y ∧
    recordHom GaussianInt gaussianI X Y s t (chainEntry φ s t) =
      dottedMap (disorientedRelabelEntry GaussianInt gaussianUnitI (identityRelabelling X.linkCode)
          (X.toCode.1.stateFinset s) (X.toCode.1.stateFinset s) ≫ y ≫
        disorientedRelabelEntry GaussianInt gaussianUnitI N
          ((Y.toCode.1.stateFinset t).image N.crossing.symm) (Y.toCode.1.stateFinset t))

variable {M N} {φ ψ : recordComplex GaussianInt gaussianI X ⟶
    recordComplex GaussianInt gaussianI Y} {s : X.State} {t : Y.State}

/-- An entry vanishes away from the two states of the move. -/
theorem HasBigonReadEntries.eq_zero (hφ : HasBigonReadEntries M N φ)
    (h : ∀ x, x = M.crossingA ∨ x = M.crossingB →
      (Y.toCode.1.stateFinset t).image N.crossing.symm ≠
      insert x ((X.toCode.1.stateFinset s).image M.old)) :
    recordHom GaussianInt gaussianI X Y s t (chainEntry φ s t) = 0 := by
  obtain ⟨y, hy, e⟩ := hφ s t
  unfold IsBigonEntry at hy
  rw [if_neg fun e' => e'.elim (h _ (.inr rfl)) (h _ (.inl rfl))] at hy
  subst hy
  refine e.trans ?_
  rw [Limits.zero_comp, Limits.comp_zero, Canon.ClarkMorrisonWalker.dottedMap_zero]

/-- An entry at one of the two states of the move is a unit times its surface. -/
theorem HasBigonReadEntries.exists_unit (hφ : HasBigonReadEntries M N φ) {x : Fin E.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB)
    (ht : (Y.toCode.1.stateFinset t).image N.crossing.symm =
      insert x ((X.toCode.1.stateFinset s).image M.old)) :
    ∃ u : GaussianIntˣ, (E.isPositive x = false → u = 1) ∧
      recordHom GaussianInt gaussianI X Y s t (chainEntry φ s t) =
        (u : GaussianInt) • dottedMap
          (disorientedRelabelEntry GaussianInt gaussianUnitI (identityRelabelling X.linkCode)
              (X.toCode.1.stateFinset s) (X.toCode.1.stateFinset s) ≫
            bigonHom M (X.toCode.1.stateFinset s) x GaussianInt gaussianUnitI ≫
            disorientedRelabelEntry GaussianInt gaussianUnitI N
              (insert x ((X.toCode.1.stateFinset s).image M.old)) (Y.toCode.1.stateFinset t)) := by
  obtain ⟨y, hy, e⟩ := hφ s t
  refine (exists_congr fun u => and_congr_right fun _ => Eq.congr_left e).2 ?_
  clear e
  revert y
  rw [ht]
  intro y hy
  obtain ⟨u, rfl, h₁⟩ := exists_unit_of_isBigonEntry _ _ hx hy
  refine ⟨u, h₁, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, Canon.ClarkMorrisonWalker.dottedMap_smul]

variable {k : PointColouring X.linkCode} {k' : PointColouring E}
  {hD : (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).IsPlanar}
  {hE : (Canon.VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hE}
  (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : Canon.LinkHomology.IsCanonicalColour X.linkCode
    (Finset.univ.filter fun c => X.linkCode.isPositive c = false) k)
  (hk' : Canon.LinkHomology.IsCanonicalColour E
    (Finset.univ.filter fun c => E.isPositive c = false) k')
  (hkeep : (ReidemeisterMove.two M).KeepsColours k k')
include hκ hκ' hk hk' hkeep

/-- The entries of two such maps agree. -/
theorem HasBigonReadEntries.recordHom_chainEntry_eq (hφ : HasBigonReadEntries M N φ)
    (hψ : HasBigonReadEntries M N ψ) (s : X.State) (t : Y.State) :
    recordHom GaussianInt gaussianI X Y s t (chainEntry φ s t) =
      recordHom GaussianInt gaussianI X Y s t (chainEntry ψ s t) := by
  by_cases h : ∀ x, x = M.crossingA ∨ x = M.crossingB →
      (Y.toCode.1.stateFinset t).image N.crossing.symm ≠
        insert x ((X.toCode.1.stateFinset s).image M.old)
  · exact (hφ.eq_zero h).trans (hψ.eq_zero h).symm
  push Not at h
  obtain ⟨x, hx, ht⟩ := h
  obtain ⟨u₁, hu₁, e₁⟩ := hφ.exists_unit hx ht
  obtain ⟨u₂, hu₂, e₂⟩ := hψ.exists_unit hx ht
  by_cases hp : E.isPositive x = false
  · rw [e₁, e₂, hu₁ hp, hu₂ hp]
  -- the square of the two new crossings
  obtain ⟨u, hu⟩ : ∃ u : Y.State, Y.toCode.1.stateFinset u =
      (insert M.crossingA (insert M.crossingB ((X.toCode.1.stateFinset s).image M.old))).image
        N.crossing := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hnot : ∀ s₁ : X.State, ∀ y, y = M.crossingA ∨ y = M.crossingB →
      (Y.toCode.1.stateFinset u).image N.crossing.symm ≠
        insert y ((X.toCode.1.stateFinset s₁).image M.old) := fun s₁ y hy e => by
    rw [hu, Finset.image_image, Equiv.symm_comp_self, Finset.image_id] at e
    rcases hy with rfl | rfl
    · have hmem := e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self M.crossingB _)
      simp [M.old_ne_crossingB, M.crossingA_ne_crossingB.symm] at hmem
    · have hmem := e ▸ Finset.mem_insert_self M.crossingA _
      simp [M.old_ne_crossingA, M.crossingA_ne_crossingB] at hmem
  have hother : ∀ t' : Y.State, t' ≠ t →
      recordHom GaussianInt gaussianI X Y s t' (chainEntry φ s t') =
        recordHom GaussianInt gaussianI X Y s t' (chainEntry ψ s t') := fun t' hne => by
    by_cases h' : ∀ y, y = M.crossingA ∨ y = M.crossingB →
        (Y.toCode.1.stateFinset t').image N.crossing.symm ≠
          insert y ((X.toCode.1.stateFinset s).image M.old)
    · exact (hφ.eq_zero h').trans (hψ.eq_zero h').symm
    push Not at h'
    obtain ⟨y, hy, ht'⟩ := h'
    have hyx : y ≠ x := fun e => hne (Y.toCode.1.stateFinset.injective
      (Finset.image_injective N.crossing.symm.injective (ht'.trans (e ▸ ht.symm))))
    have hp' : E.isPositive y = false := by
      have hab := Canon.ClarkMorrisonWalker.isPositive_crossingB M
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    obtain ⟨w₁, hw₁, f₁⟩ := hφ.exists_unit hy ht'
    obtain ⟨w₂, hw₂, f₂⟩ := hψ.exists_unit hy ht'
    rw [f₁, f₂, hw₁ hp', hw₂ hp']
  have hdiff : (recordHom GaussianInt gaussianI X Y s t (chainEntry φ s t) -
        recordHom GaussianInt gaussianI X Y s t (chainEntry ψ s t)) ≫
      dottedMap (edgeMap (R := GaussianInt) gaussianI Y.linkCode (Y.toCode.1.stateFinset t)
        (Y.toCode.1.stateFinset u)) = 0 := by
    refine Eq.trans ?_ ((congrArg₂ (· - ·)
      ((sum_recordHom_chainEntry_comp_edgeMap φ s u).trans (Finset.sum_eq_zero fun s₁ _ =>
        (congrArg (_ ≫ ·) (hφ.eq_zero (hnot s₁))).trans Limits.comp_zero))
      ((sum_recordHom_chainEntry_comp_edgeMap ψ s u).trans (Finset.sum_eq_zero fun s₁ _ =>
        (congrArg (_ ≫ ·) (hψ.eq_zero (hnot s₁))).trans Limits.comp_zero))).trans
        (sub_zero _))
    refine Eq.trans ?_ (Finset.sum_sub_distrib (s := Finset.univ) _ _)
    refine Eq.symm ((Finset.sum_eq_single t (fun t' _ hne => ?_)
      fun hn => absurd (Finset.mem_univ t) hn).trans ?_)
    · exact sub_eq_zero.2 (congrArg (· ≫ _) (hother t' hne))
    · exact (Preadditive.sub_comp _ _ _).symm
  have hB₁ : Y.toCode.1.stateFinset t =
      (insert x ((X.toCode.1.stateFinset s).image M.old)).image N.crossing := by
    rw [← ht, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  rw [e₁, e₂, ← sub_smul, Linear.smul_comp] at hdiff
  rw [e₁, e₂, sub_eq_zero.1 (Canon.ClarkMorrisonWalker.eq_zero_of_smul_dottedMap_dressed M
    (fun z hz => by simpa using hz) (by decide) hκ hκ' hk hk' hkeep
    (identityRelabelling X.linkCode) N (X.toCode.1.stateFinset s) Finset.image_id.symm hx hB₁ hu
    _ hdiff)]

/-- **A map with the entries of the move is the map read.** -/
theorem eq_readChainMap_of_isBigonEntry (hφ : HasBigonReadEntries M N φ)
    {f : Canon.ClarkMorrisonWalker.disorientedComplex X.linkCode
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex Y.linkCode
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI _)}
    (hf : HasBigonReadEntries M N (Diagram.PD.readChainMap (ω := gaussianI)
      (o := X.toCode.2) (o' := Y.toCode.2) f)) :
    φ = Diagram.PD.readChainMap (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) f :=
  eq_readChainMap fun s t => (hφ.recordHom_chainEntry_eq hκ hκ' hk hk' hkeep hf s t).trans
    (recordHom_chainEntry_readChainMap _ s t)

end ClarkMorrisonWalker

end
