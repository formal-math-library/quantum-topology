import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopAddition
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Move
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Final
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local

/-!
# What dies when punctures are filled in

A local function of graphs off finitely many points that takes one value on graphs which differ
by a replacement in a small disc round one of the points kills the null combinations of the
surface with the points filled in: these are carried off the points by a homeomorphism that fixes
given graphs.

## Main definitions

* `BordismPresentation.StringNets.IsOneValuedAt`: one value on replacements at a point.
* `BordismPresentation.StringNets.discNull`: the null combinations of the discs in a part.

## Main results

* `BordismPresentation.StringNets.exists_move_avoid`: graphs are moved off finitely many points.
* `BordismPresentation.StringNets.IsLocalIn.linearCombination_eq_zero`: what dies.
* `BordismPresentation.StringNets.ker_inclusion_le_ker`: the kernel of the inclusion.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Filter Topology Function
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

section Moves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

variable [T2Space S]

/-- **Graphs are moved off finitely many points** by a homeomorphism that fixes a closed set off
them. -/
theorem exists_move_avoid {P : Set S} (hP : P.Finite) {A : Set S} (hA : IsClosed A)
    (hAP : Disjoint A P) {ι : Type*} [Finite ι] (Γ : ι → ColouredGraph C σ univ) :
    ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ (∀ x ∈ A, φ x = x) ∧
      ∀ i, Disjoint (φ '' (Γ i).support) P := by
  suffices H : ∀ Q ⊆ P, ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ (∀ x ∈ A ∪ P \ Q, φ x = x) ∧
      ∀ i, Disjoint (φ '' (Γ i).support) Q from
    (H P Subset.rfl).imp fun φ h => ⟨h.1, fun x hx => h.2.1 x (.inl hx), h.2.2⟩
  intro Q hQP
  induction Q, hP.subset hQP using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl S, IsSurfaceAut.refl, fun x _ => rfl, by simp⟩
  | @insert a Q haQ _ ih =>
    obtain ⟨ha, hQ⟩ := insert_subset_iff.1 hQP
    obtain ⟨φ, hφ, hfix, hdis⟩ := ih hQ
    have hO : (A ∪ P \ {a})ᶜ ∈ 𝓝 a :=
      (hA.union (hP.sdiff.isClosed)).isOpen_compl.mem_nhds fun h => h.elim
        (fun h => disjoint_left.1 hAP h ha) fun h => h.2 rfl
    obtain ⟨g, hg, hgc, -, hgO⟩ := exists_puncture_disc (σ := σ) hP ha hO
    have hg' : IsEmbeddedDisc σ univ (φ.symm ∘ g) := (hφ.disc_symm hg).mono (subset_univ _)
    obtain ⟨w, hw, hwΓ⟩ := exists_mem_forall_notMem isOpen_openUnitSquare
      ⟨squareCentre, interior_unitSquare ▸ squareCentre_mem_interior⟩
      fun i => isClosed_interior_eq_empty_preimage_support (Γ i) hg'
    have hc : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
    obtain ⟨F, hF, hFw, -, -⟩ := exists_isPlaneAut_segment isOpen_openUnitSquare Subset.rfl
      ((interior_unitSquare ▸ isPiece_unitSquare.convex.interior :
        Convex ℝ openUnitSquare).segment_subset hw hc)
    obtain ⟨ψ, hψ, hψe⟩ := exists_surfaceAut_discMap hg hF
    have hfixψ : ∀ x ∈ A ∪ P \ {a}, ψ x = x := fun x hx => by
      rw [hψe]
      exact discMap_of_notMem fun ⟨z, hz, e⟩ => hgO hz (e ▸ hx)
    have hψw : ψ (g w) = a := by
      rw [hψe, discMap_apply hg _ (openUnitSquare_subset hw), hFw]
      exact hgc
    refine ⟨φ.trans ψ, hφ.trans hψ, fun x hx => ?_, fun i => ?_⟩
    · have hx' : x ∈ A ∪ P \ Q := hx.imp id fun h => ⟨h.1, fun h' => h.2 (mem_insert_of_mem _ h')⟩
      rw [Homeomorph.trans_apply, hfix x hx']
      exact hfixψ x (hx.imp id fun h => ⟨h.1, fun h' => h.2 (h' ▸ mem_insert a Q)⟩)
    · rw [disjoint_right]
      rintro b hb ⟨x, hx, hxb⟩
      rw [Homeomorph.trans_apply] at hxb
      rcases mem_insert_iff.1 hb with rfl | hbQ
      · refine hwΓ i ⟨openUnitSquare_subset hw, ?_⟩
        rw [mem_preimage, Function.comp_apply, ← ψ.injective (hxb.trans hψw.symm),
          φ.symm_apply_apply]
        exact hx
      · have hbb : ψ b = b := hfixψ b (.inr ⟨hQ hbQ, fun e => haQ (e ▸ hbQ)⟩)
        exact disjoint_right.1 (hdis i) hbQ ⟨x, hx, ψ.injective (hxb.trans hbb.symm)⟩

/-- Round every point off finitely many there is a plane chart off them. -/
theorem exists_planeChart_compl {P : Set S} (hP : P.Finite) {x : S} (hx : x ∉ P) :
    ∃ Ψ O, IsPlaneChart σ Ψ O ∧ x ∈ Ψ '' O ∧ Disjoint (Ψ '' O) P := by
  obtain ⟨g, hgc, hinj, hmaps, hdisc⟩ :=
    exists_chartDisc (σ := σ) (hP.isClosed.isOpen_compl.mem_nhds hx) isCompact_unitSquare
      squareCentre
  have hd : IsEmbeddedDisc σ Pᶜ g := hdisc (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _)
  refine ⟨g, openUnitSquare,
    ⟨isOpen_openUnitSquare, interior_unitSquare ▸ isPiece_unitSquare.convex.interior,
      hinj.mono openUnitSquare_subset, isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl,
      fun A hA hsub => ?_⟩,
    ⟨squareCentre, interior_unitSquare ▸ squareCentre_mem_interior, hgc⟩,
    disjoint_left.2 fun y ⟨z, hz, e⟩ hy => hmaps (openUnitSquare_subset hz) (e ▸ hy)⟩
  have hd' := hdisc A hA fun y hy => openUnitSquare_subset (hsub (mem_image_of_mem A hy))
  exact ⟨hd'.isPLMap, hd'.injOn, fun y hy => mem_image_of_mem g (hsub (mem_image_of_mem A hy)),
    hd'.positive⟩

end Moves

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {P Q U : Set S} {M : Type w}

/-- The function `f` takes one value on graphs that agree outside a disc with centre `p` and no
other point of `Q`, are in general position with its two halves and have one value in it. -/
def IsOneValuedAt (Q : Set S) (p : S) (f : ColouredGraph C σ U → M) : Prop :=
  ∀ g, IsEmbeddedDisc σ univ g → g squareCentre = p → g '' unitSquare ∩ Q = {p} →
    ∀ G G' : ColouredGraph C σ U, G.AgreeOutside G'.toGraphData (g '' unitSquare) →
    (∀ H ∈ ({G, G'} : Set (ColouredGraph C σ U)),
      IsTransverse H.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
      IsTransverse H.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
      g ⟨0, 1 / 2⟩ ∉ H.support ∧ g ⟨1, 1 / 2⟩ ∉ H.support) →
    ∀ L c, HasValue G.toGraphData g unitSquare L c → HasValue G'.toGraphData g unitSquare L c →
      f G = f G'

variable (k σ) in
/-- The combinations of graphs in `U` spanned by the null combinations of the discs in `W`. -/
noncomputable def discNull (W U : Set S) : Submodule k (ColouredGraph C σ U →₀ k) :=
  Submodule.span k {c | ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → ColouredGraph C σ U)
    (L : List (Leg C)) (h : ℂ → S) (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    IsEmbeddedDisc σ W h ∧ (∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) ∧
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
    ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)}

variable [T2Space S] [AddCommGroup M] [Module k M] {f : ColouredGraph C σ Pᶜ → M}

/-- A local function that takes one value on replacements at the punctures is locally null in every
disc off the other points. -/
theorem IsLocalIn.isLocallyNull (hf : IsLocalIn k Qᶜ f) (hQ : Q.Finite) (hPQ : P ⊆ Q)
    (habs : ∀ p ∈ P, IsOneValuedAt Q p f) {h : ℂ → S} (hh : MapsTo h unitSquare (Q \ P)ᶜ) :
    IsLocallyNull k P h f where
  chart z hz hzP := by
    obtain ⟨Ψ, O, hΨ, hx, hdis⟩ := exists_planeChart_compl (σ := σ) hQ fun hzQ => hh hz ⟨hzQ, hzP⟩
    exact ⟨Ψ, O, hΨ, hx, hdis.mono_right hPQ, fun A hA hsub => hf.kills
      ((hΨ.disc A hA hsub).mono (subset_compl_iff_disjoint_right.2 hdis))⟩
  puncture z hz hzP := ⟨(Q \ P)ᶜ, hQ.sdiff.isClosed.isOpen_compl.mem_nhds (hh hz),
    fun g hg hgN hgc hgP => habs _ hzP g hg hgc (hgP ▸ subset_antisymm
      (fun x hx => ⟨hx.1, by_contra fun hxP => hgN hx.1 ⟨hx.2, hxP⟩⟩)
      (inter_subset_inter_right _ hPQ))⟩

/-- **The null combinations of the surface with punctures filled in die** under a local function
that takes one value on replacements at the punctures. -/
theorem IsLocalIn.linearCombination_eq_zero (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C)
    (hQ : Q.Finite) (hPQ : P ⊆ Q) (habs : ∀ p ∈ P, IsOneValuedAt Q p f)
    {c : ColouredGraph C σ Pᶜ →₀ k}
    (hc : Finsupp.lmapDomain k k (ColouredGraph.ofSubset (subset_univ Pᶜ)) c ∈
      discNull k σ (Q \ P)ᶜ univ) : Finsupp.linearCombination k f c = 0 := by
  classical
  have hP := hQ.subset hPQ
  obtain ⟨T, hT, hcT⟩ := Submodule.mem_span_finite_of_mem_span hc
  choose n a G L h y hd hval hag hsum hx using fun x : T => hT x.2
  -- the rims as graphs
  have hloop : ∀ x : T, IsFreeLoop univ
      (ColouredGraph.empty σ univ : ColouredGraph C σ univ).toGraphData (h x ∘ rim) := fun x =>
    { isPLPath := isPLPath_comp ((hd x).mono (subset_univ _)) RimLoop.isPLPath_rim
        fun t => RimLoop.rim_mem
      closed := by simp [RimLoop.rim_zero, RimLoop.rim_one]
      injOn := fun s hs t ht e => rim_injOn hs ht ((hd x).injOn
        (RimLoop.rim_mem (Ico_subset_Icc_self hs)) (RimLoop.rim_mem (Ico_subset_Icc_self ht)) e)
      mapsTo := fun t _ => ⟨trivial, by simp [GraphData.support, ColouredGraph.empty]⟩ }
  choose R hR using fun x => exists_loopGraph isOpen_univ _ (hloop x) (𝟙_ C)
  -- the move
  obtain ⟨φ, hφ, hfix, hav⟩ := exists_move_avoid (σ := σ) hP
    (A := (⋃ H ∈ c.support, H.support) ∪ Q \ P)
    ((c.support.finite_toSet.isClosed_biUnion fun H _ => isClosed_support H).union
      hQ.sdiff.isClosed)
    (disjoint_union_left.2 ⟨disjoint_iUnion₂_left.2 fun H _ => disjoint_right.2 fun p hp =>
      notMem_support (U := Pᶜ) (not_not.2 hp) H, disjoint_sdiff_left⟩)
    (Sum.elim (fun i : Σ x : T, Fin (n x) => G i.1 i.2) R)
  -- a graph of the surface after the move
  let ev : ColouredGraph C σ univ → M := fun H =>
    if hH : ∃ H' : ColouredGraph C σ Pᶜ, H'.toGraphData = mapData φ H.toGraphData then
      f hH.choose else 0
  have hev : ∀ (H : ColouredGraph C σ univ) (H' : ColouredGraph C σ Pᶜ),
      H'.toGraphData = mapData φ H.toGraphData → ev H = f H' := fun H H' e => by
    have hH : ∃ H' : ColouredGraph C σ Pᶜ, H'.toGraphData = mapData φ H.toGraphData := ⟨H', e⟩
    show dite _ _ _ = _
    rw [dif_pos hH]
    exact congrArg f (colouredGraph_ext (hH.choose_spec.trans e.symm))
  have hmove : ∀ H : ColouredGraph C σ univ, Disjoint (φ '' H.support) P →
      ∃ H' : ColouredGraph C σ Pᶜ, H'.toGraphData = mapData φ H.toGraphData := fun H hH =>
    exists_graph_compl (mapGraph hφ (mapsTo_univ φ univ) H) hP
      (by show Disjoint (mapData φ H.toGraphData).support P; rwa [support_mapData])
  -- it kills the null combinations
  have hkill : Submodule.span k (T : Set (ColouredGraph C σ univ →₀ k)) ≤
      LinearMap.ker (Finsupp.linearCombination k ev) := by
    refine Submodule.span_le.2 fun x hxT => ?_
    obtain ⟨x, rfl⟩ : ∃ x' : T, (x' : ColouredGraph C σ univ →₀ k) = x := ⟨⟨x, hxT⟩, rfl⟩
    choose G' hG' using fun i => hmove (G x i) (hav (.inl ⟨x, i⟩))
    have hrim : ∀ z ∈ unitSquare, (φ ∘ h x) z ∈ P → z ∈ openUnitSquare := fun z hz hzP => by
      by_contra hzo
      obtain ⟨θ, hθ, rfl⟩ := exists_rim_eq ⟨hz, hzo⟩
      refine disjoint_left.1 (hav (.inr x)) (mem_image_of_mem φ ?_) hzP
      show _ ∈ (R x).toGraphData.support
      rw [hR x, support_loopData]
      exact .inr ⟨θ, Ico_subset_Icc_self hθ, rfl⟩
    have hkills : KillsNullGraphs k f (φ ∘ h x) :=
      IsLocallyNull.killsNullGraphs hC ((hφ.disc (hd x)).mono (subset_univ _)) hP hrim
        (hf.isLocallyNull hQ hPQ habs fun z hz hzQ => (hd x).mapsTo hz
          (φ.injective (hfix _ (.inr hzQ)) ▸ hzQ))
    rw [SetLike.mem_coe, LinearMap.mem_ker, hx x, map_sum]
    simp only [Finsupp.linearCombination_single, hev _ _ (hG' _)]
    refine hkills (a x) G' (L x) (y x) (fun i j => ?_) (fun i => ?_) (hsum x)
    · rw [GraphData.AgreeOutside, hG' i, hG' j, image_comp]
      exact AgreeOutside.mapData (hag x i j)
    · rw [hG' i]
      exact HasValue.mapData φ.injective (hval x i)
  -- on the given combination nothing moves
  have hc := hkill hcT
  rw [LinearMap.mem_ker, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at hc
  rw [← hc, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hsame : ∀ x ∈ H.support, φ x = x := fun x hx => hfix x (.inl (mem_biUnion hH hx))
  obtain ⟨H', hH'⟩ := hmove (H.ofSubset (subset_univ _)) (by
    show Disjoint (φ '' H.support) P
    rw [EqOn.image_eq (f₂ := id) hsame, image_id]
    exact disjoint_right.2 fun p hp => notMem_support (U := Pᶜ) (not_not.2 hp) H)
  refine congrArg (c H • ·) ?_
  rw [Function.comp_apply, hev _ _ hH']
  refine hf.congr ?_
  rw [GraphData.AgreeOutside, hH']
  exact agreeOutside_mapData_of_fix H hsame ∅

/-- **The kernel of the inclusion dies** under a linear function that takes one value on
replacements at the punctures. -/
theorem ker_inclusion_le_ker [MonoidalPreadditive C] [MonoidalLinear k C] (hC : IsUnitCentral C)
    (hP : P.Finite) (f : NetSpace k C σ Pᶜ →ₗ[k] M)
    (habs : ∀ p ∈ P, ∀ g, IsEmbeddedDisc σ univ g → g squareCentre = p →
      g '' unitSquare ∩ P = {p} →
      ∀ G G' : ColouredGraph C σ Pᶜ, G.AgreeOutside G'.toGraphData (g '' unitSquare) →
      (∀ H ∈ ({G, G'} : Set (ColouredGraph C σ Pᶜ)),
        IsTransverse H.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
        IsTransverse H.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
        g ⟨0, 1 / 2⟩ ∉ H.support ∧ g ⟨1, 1 / 2⟩ ∉ H.support) →
      ∀ L c, HasValue G.toGraphData g unitSquare L c → HasValue G'.toGraphData g unitSquare L c →
        f (netClass k σ (Finsupp.single G 1)) = f (netClass k σ (Finsupp.single G' 1))) :
    LinearMap.ker (inclusion k σ (subset_univ Pᶜ)) ≤ LinearMap.ker f := by
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [LinearMap.mem_ker, Submodule.mkQ_apply] at hv
  have key := (isLocalIn_netClass.comp f).linearCombination_eq_zero hC hP Subset.rfl habs
    (c := c) (by
      rw [sdiff_self, compl_empty]
      exact (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.mapQ_apply _ _ _ _).symm.trans hv))
  rw [LinearMap.mem_ker, ← key]
  refine (congrArg (fun x => f (netClass k σ x)) c.sum_single).symm.trans ?_
  simp only [Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finset.sum_congr rfl fun H _ => ?_
  dsimp only
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  rfl

end BordismPresentation.StringNets
