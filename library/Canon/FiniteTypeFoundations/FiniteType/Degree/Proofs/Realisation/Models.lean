/-
Straightened flat models of the Y-graphs of a surgery bracket.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.Transport
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Straighten
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Push

/-!
# Flat models of the Y-graphs of a bracket

Y-graphs with atlases without twists, whose leaves are numbered by the slots of the node, have
flat models with disjoint images in which the bands between the radii `1` and `101/100` of the
charts of the leaves are the bands between the cores and their parallels.  The atlases are first
squeezed into the neighbourhoods of the solid tori of a bracket, so that the surgeries of the
bracket are surgeries along the solid tori of the models.

## Main results

* `FiniteTypeFoundations.exists_flatFrame`: the flat model of one squeezed atlas.
* `FiniteTypeFoundations.exists_straightModels`: the models of the Y-graphs of a bracket.
-/

open Set Metric Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

section Frame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **The flat model of an atlas in a given neighbourhood.**  An atlas without twists of a
Y-graph, with its leaves numbered by the slots of the node, gives a copy of the flat Y-clasper
in any neighbourhood of the Y-graph, which agrees with the charts of the leaves on the standard
annulus and whose solid tori form a system of the Y-graph. -/
theorem exists_flatFrame {G : GraphClasper o γ} (hY : G.IsYGraph)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ)
    {la : Fin 3 → Fin G.numLeaves} (hla : Function.Bijective la)
    (hslot : ∀ i u, (ends (Sum.inl (la i))).1 = (ends (Sum.inr (Sum.inr (u, i)))).1)
    {U : Set M} (hU : IsOpen U) (hsub : G.carrier ⊆ U) :
    ∃ (J : ℝ × ℂ → M) (σ : Fin G.numEdges × Bool ≃ Bool × Fin 3),
      InjOn J flatYDomain ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J flatYDomain ∧
      (∀ y ∈ flatYDomain, stdOr.PreservesAt o J y) ∧ J '' flatYDomain ⊆ U ∧
      (∀ i, ∀ p ∈ stdAnnulus, J (flatYChart (Sum.inl i) p) = χ (Sum.inl (la i)) p) ∧
      G.IsSurgeryTube (J '' flatYDomain) fun x => J ∘ flatYTube (σ x) := by
  obtain ⟨hn, hl, hd, -⟩ := hY
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hn hl hd hla hslot hA hsub ends χ la ⊢
  subst hn hl hd
  have hne : ne = 3 := by
    have := Fintype.card_congr ends
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  subst hne
  obtain ⟨χ', hA', himg, heq⟩ := hA.exists_isAtlas_subset_eqOn hU hsub
  have hinj : Function.Injective fun k : Fin 3 => (ends (Sum.inr (Sum.inr (0, k)))).1 := by
    intro k k' e
    rcases eq_or_eq_of_ends_fst_eq (x := Sum.inr (Sum.inr ((0 : Fin 1), k')))
      (a := Sum.inl (la k)) (b := Sum.inr (Sum.inr (0, k))) (by simp) (hslot k 0).symm
      (e.symm.trans (hslot k 0).symm) with h | h
    · exact absurd h (by simp)
    · simpa using h.symm
  let πl : Fin 3 ≃ Fin 3 := Equiv.ofBijective la hla
  have hg : ∀ x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3,
      (ends (Sum.map πl (Sum.map (Equiv.refl (Fin 0)) (Prod.map (Equiv.refl (Fin 1)) id)) x)).1 =
        (ends (Sum.inr (Sum.inr (0, (flatYEnds x).1)))).1 := by
    rintro (k | d | ⟨v, k⟩)
    · exact hslot k 0
    · exact d.elim0
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
  have hrel := hA'.relabel πl (Equiv.refl _) (Equiv.refl _)
    (edge' := fun e => edge (ends (Sum.inr (Sum.inr (0, e)))).1) (ends' := flatYEnds)
    (twist' := fun _ => false)
    (fun x y => by rw [hg, hg]; exact hinj.eq_iff.symm) (fun _ => rfl) (fun x => by rw [hg])
  have hflat := isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)
  have : Nonempty M := ⟨χ (Sum.inr (Sum.inr 0)) 0⟩
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := hflat.exists_comparison hrel
  let πp : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 :=
    Equiv.sumCongr πl (Equiv.refl _)
  let πc : Fin 3 ⊕ Fin 0 ⊕ Fin 1 ≃ Fin 3 ⊕ Fin 0 ⊕ Fin 1 := Equiv.sumCongr πl (Equiv.refl _)
  have himage : J '' flatYDomain = ⋃ c, χ' c '' chartDomain c := by
    rw [flatYDomain, image_iUnion, ← πc.surjective.iUnion_comp (fun c => χ' c '' chartDomain c)]
    refine iUnion_congr fun c => ?_
    rcases c with k | d | v
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inl k) p hp
    · exact d.elim0
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inr (Sum.inr v)) p hp
  refine ⟨J, ends.symm.trans (πp.symm.trans flatYPlace.symm), hJinj,
    fun y hy => (hJsm y hy).contMDiffWithinAt, hJor, ?_, fun i p hp => ?_,
    ends, _, χ', hA', himage, fun x t w hw => ?_⟩
  · rw [himage]
    exact iUnion_subset fun c => (himg c).trans inter_subset_left
  · exact (hJ (Sum.inl i) p (stdStar_subset_chartDomain (nn := 1) _ (Or.inl hp))).trans
      (heq _ (Or.inl hp))
  · obtain ⟨y, rfl⟩ := πp.surjective x
    show J (flatYTube (flatYPlace.symm (πp.symm (ends.symm (ends (πp y))))) (t, w)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, flatYTube, Equiv.apply_symm_apply,
      placeTube_of_norm_le_one _ isDiscCompression_discCompress y t hw]
    have hmem := slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (hw.trans one_le_two)
    rcases y with k | d | ⟨v, k⟩
    · exact hJ (Sum.inl k) _ hmem
    · exact d.elim0
    · exact hJ (Sum.inr (Sum.inr v)) _ hmem

end Frame

variable {g f n : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- A compactly supported homeomorphism of the region of the flat Y-clasper is carried into all
flat models at once. -/
theorem IsLeafModel.exists_homeomorph {J : Fin n → ℝ × ℂ → P.space.carrier}
    (hJ : IsLeafModel P J) {Ψ : ℝ × ℂ → ℝ × ℂ} (hc : Continuous Ψ) (hb : Function.Bijective Ψ)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKD : K ⊆ flatYDomain) (hid : EqOn Ψ id Kᶜ) :
    ∃ (Φ : P.space.carrier ≃ₜ P.space.carrier) (C : Set P.space.carrier), IsCompact C ∧
      (∀ y ∉ C, Φ y = y) ∧ ∀ v, ∀ y ∈ flatYDomain, Φ (J v y) = J v (Ψ y) := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hfix : EqOn Ψ id (closure Kᶜ) := hid.closure hc continuous_id
  have hclosed : IsClosedMap Ψ := fun S hS => by
    have e : Ψ '' S = Ψ '' (S ∩ K) ∪ S ∩ closure Kᶜ := by
      ext y
      refine ⟨fun ⟨x, hx, hy⟩ => ?_, ?_⟩
      · by_cases h : x ∈ K
        · exact Or.inl ⟨x, ⟨hx, h⟩, hy⟩
        · obtain rfl : x = y := (hid h).symm.trans hy
          exact Or.inr ⟨hx, subset_closure h⟩
      · rintro (⟨x, ⟨hx, -⟩, hy⟩ | ⟨hy, hy'⟩)
        · exact ⟨x, hx, hy⟩
        · exact ⟨y, hy, hfix hy'⟩
    rw [e]
    exact ((hK.inter_left hS).image hc).isClosed.union (hS.inter isClosed_closure)
  have hmem : ∀ y, y ∈ flatYDomain ↔ Ψ y ∈ flatYDomain := fun y => by
    constructor <;> intro hy <;> by_contra hy'
    · have e : Ψ (Ψ y) = Ψ y := hid fun h => hy' (hKD h)
      exact hy' ((hb.1 e).symm ▸ hy)
    · exact hy' ((hid fun h => hy' (hKD h)) ▸ hy : id y ∈ flatYDomain)
  let Ψ' : flatYDomain ≃ₜ flatYDomain :=
    (isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, hclosed, hb⟩).homeomorph.subtype hmem
  let j : Fin n × flatYDomain → P.space.carrier := fun z => J z.1 z.2
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_prod_of_discrete_left.2 fun v => (hJ.contMDiffOn v).continuousOn.domRestrict
    · rintro ⟨v, y⟩ ⟨w, z⟩ (e : J v y = J w z)
      obtain rfl : v = w := by_contra fun h =>
        disjoint_left.1 (hJ.disjoint h) ⟨_, y.2, rfl⟩ ⟨_, z.2, e.symm⟩
      exact Prod.ext rfl (Subtype.ext (hJ.injOn v y.2 z.2 e))
    · intro S hS
      have e : j '' S = ⋃ v, J v '' (Subtype.val '' (Prod.mk v ⁻¹' S)) := by
        ext y
        simp only [j, mem_image, mem_iUnion, mem_preimage]
        constructor
        · rintro ⟨⟨v, x⟩, hx, rfl⟩
          exact ⟨v, x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨v, _, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(v, x), hx, rfl⟩
      rw [e]
      refine isOpen_iUnion fun v => ?_
      have hO : IsOpen (Subtype.val '' (Prod.mk v ⁻¹' S) : Set (ℝ × ℂ)) :=
        isOpen_flatYDomain.isOpenMap_subtype_val _ (hS.preimage (by fun_prop))
      have hsub : (Subtype.val '' (Prod.mk v ⁻¹' S) : Set (ℝ × ℂ)) ⊆ flatYDomain :=
        Subtype.coe_image_subset _ _
      exact Manifold.isOpen_image_of_preservesAt stdOr P.space.orientation hO
        (fun y _ => BoundarylessManifold.isInteriorPoint) ((hJ.contMDiffOn v).mono hsub)
        fun y hy => hJ.preservesAt v y (hsub hy)
  let K' : Set (Fin n × flatYDomain) := univ ×ˢ (Subtype.val ⁻¹' K)
  have hK' : IsCompact K' :=
    isCompact_univ.prod (IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKD))
  obtain ⟨Φ, hΦ, hΦid⟩ := Canon.exists_homeomorph_extend hj
    ((Homeomorph.refl (Fin n)).prodCongr Ψ') hK' fun z hz =>
      Prod.ext rfl (Subtype.ext (hid fun h => hz ⟨mem_univ _, h⟩))
  exact ⟨Φ, j '' K', hK'.image hj.continuous, hΦid, fun v y hy => hΦ (v, ⟨y, hy⟩)⟩

/-- **Straightened flat models of the Y-graphs of a bracket.**  The bands between the radii `1`
and `101/100` in the given charts of the leaves are those between the cores and the parallels of
the leaves of the models, and the surgeries of the bracket are along the solid tori of the
models. -/
theorem exists_straightModels {M₀ : LagrangianClass g f}
    {G : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {ends : ∀ v, Fin (G v).numLeaves ⊕ Fin (G v).numDiskLeaves ⊕ Fin (G v).numNodes × Fin 3 ≃
      Fin (G v).numEdges × Bool}
    {χ : ∀ v, Fin (G v).numLeaves ⊕ Fin (G v).numDiskLeaves ⊕ Fin (G v).numNodes → ℝ × ℂ →
      P.space.carrier}
    (hA : ∀ v, IsAtlas P.space.orientation ∅ (G v).leaf (G v).diskLeaf (G v).node (G v).edge
      (ends v) (fun _ => false) (χ v))
    {la : ∀ v, Fin 3 → Fin (G v).numLeaves} (hla : ∀ v, Function.Bijective (la v))
    (hslot : ∀ v i u, (ends v (Sum.inl (la v i))).1 = (ends v (Sum.inr (Sum.inr (u, i)))).1)
    {x : yGraphClass M₀ →₀ ℚ} (hx : IsSurgeryBracket M₀ P G x) :
    ∃ (J : Fin n → ℝ × ℂ → P.space.carrier) (R : Finset (Fin n) → Cobordism g f)
      (W : Finset (Fin n) → yGraphClass M₀),
      IsLeafModel P J ∧
      (∀ p, Quot.mk _ (R p) = (W p).1.1 ∧
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) (R p)) ∧
      x = ∑ p : Finset (Fin n), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1 ∧
      ∀ v i (z : Circle), ∀ r ∈ Icc (1 : ℝ) (101 / 100),
        J v (flatYChart (Sum.inl i) (0, ((r * leafRadius z : ℝ) : ℂ) * z)) =
          χ v (Sum.inl (la v i)) (0, (r : ℂ) * z) := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, κ, R, W, hG, hU, hR, rfl⟩ := hx
  choose J₀ σ hinj hsm hor hJU hval hT using fun v =>
    exists_flatFrame (hG v).1 (hA v) (hla v) (hslot v) (hG v).2.isOpen (hG v).2.carrier_subset_tube
  have hJ₀ : IsLeafModel P J₀ := ⟨hinj, hsm, hor, fun v w hvw => (hU hvw).mono (hJU v) (hJU w)⟩
  -- the solid tori of the bracket are pushed onto those of the models
  choose Φ₁ e S hΦ₁ hΦv using fun v => (hG v).2.exists_push (hT v)
  obtain ⟨Ψ₁, hΨ₁, hΨU, -⟩ := Manifold.exists_isPush_pieces (S := U)
    (fun v => (hΦ₁ v).mono (union_subset subset_rfl (hJU v))) hU
  obtain ⟨ψ, -, -, -, -, hψ, C, hC, -, hfix⟩ := hΨ₁
  -- the straightening
  obtain ⟨Ψ, K, hKD, hK, hb, hΨs, hΨo, hid, hval'⟩ := exists_straightening
  have hmaps : ∀ y ∈ flatYDomain, Ψ y ∈ flatYDomain := fun y hy => by
    by_contra h
    have e : Ψ (Ψ y) = Ψ y := hid fun hh => h (hKD hh)
    exact h ((hb.1 e).symm ▸ hy)
  obtain ⟨Φ, C', hC', hΦid, hΦ⟩ := hJ₀.exists_homeomorph hΨs.continuous hb hK hKD hid
  refine ⟨fun v => J₀ v ∘ Ψ, R, W, ⟨fun v => ?_, fun v => ?_, fun v y hy => ?_, fun v w hvw => ?_⟩,
    fun p => ⟨(hR p).1, ?_⟩, rfl, fun v i z r hr => ?_⟩
  · exact (hinj v).comp hb.1.injOn hmaps
  · exact (hsm v).comp hΨs.contMDiffOn hmaps
  · exact Manifold.Orientation.PreservesAt.comp (hor v _ (hmaps y hy)) (hΨo y)
      (((hsm v).contMDiffAt (isOpen_flatYDomain.mem_nhds (hmaps y hy))).mdifferentiableAt (by simp))
      (hΨs.mdifferentiableAt (by simp))
  · exact (hJ₀.disjoint hvw).mono (image_subset_iff.2 fun y hy => mem_image_of_mem _ (hmaps y hy))
      (image_subset_iff.2 fun y hy => mem_image_of_mem _ (hmaps y hy))
  · have h₁ := (hR p).2.comp_support Ψ₁.toHomeomorph hC fun x hx =>
      (hψ x).symm.trans (hfix 1 x hx)
    have h₂ : M.IsSurgeryAlong P (fun x : (Σ v : p, Fin (G v).numEdges × Bool) =>
        J₀ x.1 ∘ flatYTube (σ x.1 (e x.1 x.2))) (R p) := by
      refine (IsSurgeryRelBoundary.turn h₁ fun x => S x.1.1 x.2).congr fun x q hq => ?_
      have h1 : ‖(turn (S x.1 x.2) q).2‖ ≤ 1 := (mem_ball_zero_iff.1 (turn_mem_tube hq).2).le
      show P.map (J₀ x.1 (flatYTube (σ x.1 (e x.1 x.2)) q)) =
        P.map (Ψ₁ (κ x.1 x.2 (turn (S x.1 x.2) q)))
      rw [hΨU x.1 _ ((hG x.1).2.apply_mem x.2 (turn (S x.1 x.2) q).1 h1),
        ← Prod.mk.eta (p := turn (S x.1 x.2) q), hΦv x.1 x.2 _ _ h1, Prod.mk.eta, turn_turn]
      rfl
    have h₃ := h₂.comp_support Φ hC' hΦid
    let ε : p × (Bool × Fin 3) ≃ Σ v : p, Fin (G v).numEdges × Bool :=
      (Equiv.sigmaEquivProd p (Bool × Fin 3)).symm.trans
        (Equiv.sigmaCongrRight fun v => ((e v).trans (σ v)).symm)
    refine (IsSurgeryRelBoundary.reindex ε h₃).congr fun x q _ => ?_
    show P.map (J₀ x.1 (Ψ (flatYTube x.2 q))) =
      P.map (Φ (J₀ x.1 (flatYTube (σ x.1 (e x.1 (((e x.1).trans (σ x.1)).symm x.2))) q)))
    rw [show σ x.1 (e x.1 (((e x.1).trans (σ x.1)).symm x.2)) = x.2 from
      ((e x.1).trans (σ x.1)).apply_symm_apply x.2, hΦ x.1 _ (flatYTube_mem_flatYDomain _ _)]
  · show J₀ v (Ψ _) = _
    rw [hval' i z r hr]
    refine hval v i _ ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
    all_goals
      have hn : ‖(r : ℂ) * z‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hr.1])]
    · show ‖(r : ℂ) * z‖ ≤ _
      linarith [hr.2]
    · refine ((Complex.re_le_norm _).trans_eq ?_).trans (show r ≤ 2 by linarith [hr.2])
      rw [norm_mul, RCLike.norm_conj, hn, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    · show _ ≤ ‖(r : ℂ) * z‖
      linarith [hr.1]

end FiniteTypeFoundations

end
