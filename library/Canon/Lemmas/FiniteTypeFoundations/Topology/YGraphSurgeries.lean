/-
Surgery along disjoint Y-graphs is surgery along one after the other.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryPiece
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgerySum
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryUnique

/-!
# Surgeries along disjoint Y-graphs

Outside the cores of one surgery the interior pieces of a cobordism are interior pieces of the
result, so the other claspers of a disjoint family live on in it, and surgery along a family of
disjoint Y-graphs is a sequence of surgeries along single Y-graphs.

## Main results

* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.exists_isYGraphSurgery`: one more Y-graph.
* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.reflTransGen`: the sequence.
-/

open Set Metric Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

variable {g f : ℕ}

/-- The cores of framed solid tori form a compact set. -/
theorem isCompact_tubeCores_of_isFramedTubes {W : Type} [TopologicalSpace W]
    [ChartedSpace Space W] [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {ι : Type}
    {κ : ι → ℝ × ℂ → W} (h : IsFramedTubes o κ) : IsCompact (GraphClasper.tubeCores κ) := by
  obtain ⟨_, hc, -, hinj⟩ := h
  unfold GraphClasper.tubeCores
  refine isCompact_iUnion fun x => ?_
  have h0 : ∀ t : ℝ, ((t, 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 := fun t =>
    ⟨trivial, mem_closedBall_self zero_le_one⟩
  have hper : Function.Periodic (fun t : ℝ => κ x (t, 0)) (2 * Real.pi) := fun t =>
    (hinj x x _ (h0 _) _ (h0 _)).2 ⟨rfl, rfl, by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  rw [← hper.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image_of_continuousOn
    ((hc x).continuousOn.comp (by fun_prop) fun t _ => h0 t)

namespace Cobordism

variable {M R : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
  {κ : ι → ℝ × ℂ → P.space.carrier}

/-- The cores in a cobordism of framed solid tori of a piece are closed and off the boundary. -/
theorem isOpen_compl_tubeCores (hκ : IsFramedTubes P.space.orientation κ) :
    IsOpen (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ ∧
      boundary 3 M.carrier ⊆ (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ := by
  have := M.isTopologicalManifold.t2Space
  rw [GraphClasper.tubeCores_comp]
  refine ⟨((isCompact_tubeCores_of_isFramedTubes hκ).image
    P.isOrientedPiece.1.continuous).isClosed.isOpen_compl, ?_⟩
  rintro _ hb ⟨w, -, rfl⟩
  obtain ⟨-, hw, -⟩ := P.isOrientedPiece.2 w
  exact hw hb

/-- The regluing map preserves the orientations off the cores. -/
theorem preservesOn_regluing (hκ : IsFramedTubes P.space.orientation κ)
    {φ : M.carrier → R.carrier} {ν : ι → ℝ × ℂ → R.carrier}
    (h : IsTopologicalRegluing (fun i => P.map ∘ κ i) φ ν)
    (hm : ∀ p, φ (M.param p) = R.param p) :
    M.orientation.PreservesOn R.orientation φ
      (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hM := M.isTopologicalManifold
  obtain ⟨hC, hb⟩ := isOpen_compl_tubeCores (M := M) hκ
  obtain ⟨-, hc, -, hinj⟩ := hκ
  have hP := P.isOrientedPiece.1
  have hsub : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ univ ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  obtain ⟨k, hk, hkI, hkκ⟩ := exists_coreEmbedding hM (κ := fun i => P.map ∘ κ i)
    (fun x => hP.continuous.comp_continuousOn ((hc x).continuousOn.mono hsub))
    fun x x' q hq q' hq' => hP.injective.eq_iff.trans (hinj x x' q (hsub hq) q' (hsub hq'))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmem : ∀ {y}, y ∈ GraphClasper.tubeCores (fun i => P.map ∘ κ i) ↔
      ∃ x ζ, k (x, ζ, ⟨0, h0⟩) = y := by
    intro y
    simp only [GraphClasper.tubeCores, mem_iUnion, mem_range]
    constructor
    · rintro ⟨x, t, rfl⟩; exact ⟨x, Circle.exp t, hkκ x t _⟩
    · rintro ⟨x, ζ, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨x, t, (hkκ x t ⟨0, h0⟩).symm⟩
  refine preservesOn_of_param hC hb ?_ h.1 hm
  rw [inter_comm]
  refine isPreconnected_inter_compl_cores hk hC (fun p => ⟨fun hp e => hp ?_, fun hp hm' => ?_⟩)
    (fun y hy => (hmem.1 (not_not.1 hy)).elim fun x ⟨ζ, e⟩ => ⟨_, e⟩) ?_ fun p => hkI p
  · exact hmem.2 ⟨p.1, p.2.1, congrArg k (Prod.ext rfl (Prod.ext rfl (Subtype.ext e.symm)))⟩
  · obtain ⟨x, ζ, e⟩ := hmem.1 hm'
    rw [← hk.injective e] at hp
    exact hp rfl
  · exact isPreconnected_iff_preconnectedSpace.2
      (have := M.compactSpace
       have := M.connectedSpace
       hM.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace)

/-- The part of a piece off the cores of some framed solid tori. -/
def coresFree {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {κ : ι → ℝ × ℂ → W}
    (hκ : IsFramedTubes o κ) : Opens W :=
  ⟨(GraphClasper.tubeCores κ)ᶜ, (isCompact_tubeCores_of_isFramedTubes hκ).isClosed.isOpen_compl⟩

/-- A set which misses framed solid tori lies off their cores. -/
theorem subset_coresFree {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {κ : ι → ℝ × ℂ → W}
    (hκ : IsFramedTubes o κ) {U : Set W}
    (hd : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ U) :
    U ⊆ (coresFree hκ : Set W) := fun w hw hm => by
  obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = w := by
    simpa [GraphClasper.tubeCores] using hm
  exact hd x _ ⟨trivial, mem_ball_self one_pos⟩ hw

theorem map_mem_compl_tubeCores {κ : ι → ℝ × ℂ → P.space.carrier}
    (hκ : IsFramedTubes P.space.orientation κ) (w : P.space.carrier) (hw : w ∈ coresFree hκ) :
    P.map w ∈ (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ := fun hm => by
  rw [GraphClasper.tubeCores_comp] at hm
  exact hw (P.isOrientedPiece.1.injective.mem_set_image.1 hm)

/-- The part of a piece off the cores, in the reglued cobordism. -/
def InteriorPiece.reglue (hκ : IsFramedTubes P.space.orientation κ)
    {φ : M.carrier → R.carrier} {ν : ι → ℝ × ℂ → R.carrier}
    (h : IsTopologicalRegluing (fun i => P.map ∘ κ i) φ ν)
    (hm : ∀ p, φ (M.param p) = R.param p) : R.InteriorPiece :=
  P.push (isOpen_compl_tubeCores hκ).1 h.1 (preservesOn_regluing hκ h hm) (coresFree hκ)
    (map_mem_compl_tubeCores hκ)

/-- Surgery along `κ` followed by surgery along the images of disjoint solid tori `κ₂` is surgery
along both. -/
theorem IsSurgeryAlong.sum_reglue {R' : Cobordism g f}
    (hκ : IsFramedTubes P.space.orientation κ)
    {φ : M.carrier → R.carrier} {ν : ι → ℝ × ℂ → R.carrier}
    (h : IsTopologicalRegluing (fun i => P.map ∘ κ i) φ ν)
    (hm : ∀ p, φ (M.param p) = R.param p) {ι₂ : Type} {κ₂ : ι₂ → ℝ × ℂ → P.space.carrier}
    (hκ₂ : IsFramedTubes P.space.orientation κ₂)
    (hd : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ κ₂ y q')
    [Nonempty (coresFree hκ)]
    (hR' : R.IsSurgeryAlong (P.reglue hκ h hm)
      (fun y => opensLift (coresFree hκ) (κ₂ y)) R') :
    M.IsSurgeryAlong P (Sum.elim κ κ₂) R' := by
  obtain ⟨-, -, φ', ν', hφ', hm'⟩ := hR'
  have hP := P.isOrientedPiece.1
  have hne : ∀ {ι' : Type} {μ : ι' → ℝ × ℂ → P.space.carrier},
      IsFramedTubes P.space.orientation μ → ∀ (x : ι') (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < 1 →
      P.map (μ x (t, w)) ∉ GraphClasper.tubeCores fun i => P.map ∘ μ i := by
    intro ι' μ hμ x t w hw hw1 hmem
    obtain ⟨y, s, e⟩ : ∃ y s, P.map (μ y (s, 0)) = P.map (μ x (t, w)) := by
      simpa [GraphClasper.tubeCores] using hmem
    exact hw ((hμ.2.2.2 y x _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hw1.le⟩).1 (hP.injective e)).2.1.symm
  have hsum := IsTopologicalRegluing.sum (κ' := fun x => P.map ∘ κ₂ x) h (hne hκ) (hne hκ₂)
    (fun x y q hq q' hq' e => hd x y q hq q' hq' (hP.injective e)) (fun y q hq => ?_) hφ'
  · have e : (fun i => P.map ∘ Sum.elim κ κ₂ i) =
        Sum.elim (fun i => P.map ∘ κ i) fun x => P.map ∘ κ₂ x :=
      funext fun x => by cases x <;> rfl
    rw [IsSurgeryAlong, e]
    exact ⟨(isOpenSolidTori_comp_of_isFramedTubes hκ hP).sumElim
      (isOpenSolidTori_comp_of_isFramedTubes hκ₂ hP)
      (fun x y q hq q' hq' e => hd x y q hq q' hq' (hP.injective e)),
      fun p hp => by
        rw [← e, GraphClasper.tubeCores_comp] at hp
        obtain ⟨w, -, hw⟩ := hp
        have hb : M.param p ∈ TopManifold.manifoldBoundary 3 M.carrier :=
          M.range_param ▸ mem_range_self p
        obtain ⟨-, hi, -⟩ := P.isOrientedPiece.2 w
        exact hi (hw ▸ hb),
      _, _, hsum, fun p => (congrArg φ' (hm p)).trans (hm' p)⟩
  · show φ (P.map (opensLift (coresFree hκ) (κ₂ y) q : P.space.carrier)) = φ (P.map (κ₂ y q))
    rw [coe_opensLift (U := coresFree hκ) fun hm'' => ?_]
    obtain ⟨x, s, e⟩ : ∃ x s, κ x (s, 0) = κ₂ y q := by
      simpa [GraphClasper.tubeCores] using hm''
    exact hd x y _ ⟨trivial, mem_ball_self one_pos⟩ q hq e

/-- A Y-graph restricted to an open set around it is a Y-graph. -/
theorem isYGraph_restrictOpens {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hG : G.IsYGraph) {U : Set P.space.carrier}
    {κG : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκG : G.IsSurgeryTube U κG)
    {O : Opens P.space.carrier} [Nonempty O] (hUO : U ⊆ (O : Set P.space.carrier)) :
    (G.restrictOpens O (hκG.exists_isAtlas_of_subset hUO)).IsYGraph := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨h1, h2, h3, ?_⟩
  rw [GraphClasper.carrier_restrictOpens]
  exact h4.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
    fun y hy => ⟨⟨y, hUO (hκG.carrier_subset_tube hy)⟩, rfl⟩

/-- An open set around a Y-graph has a point. -/
theorem nonempty_of_isYGraph {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hG : G.IsYGraph) {U : Set P.space.carrier}
    {κG : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκG : G.IsSurgeryTube U κG)
    {O : Opens P.space.carrier} (hUO : U ⊆ (O : Set P.space.carrier)) : Nonempty O :=
  hG.2.2.2.nonempty.elim fun w hw => ⟨⟨w, hUO (hκG.carrier_subset_tube hw)⟩⟩

/-- **One more Y-graph**: if `R` is the surgery of `M` along `κ`, the surgery along one more
Y-graph, disjoint from the solid tori `κ`, is a Y-graph surgery of `R`. -/
theorem IsSurgeryAlong.exists_isYGraphSurgery (h : M.IsSurgeryAlong P κ R)
    (hκ : IsFramedTubes P.space.orientation κ)
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} (hG : G.IsYGraph)
    {U : Set P.space.carrier} {κG : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκG : G.IsSurgeryTube U κG)
    (hd : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ U) :
    ∃ R' : Cobordism g f, R.IsYGraphSurgery R' ∧ M.IsSurgeryAlong P (Sum.elim κ κG) R' := by
  obtain ⟨-, -, φ, ν, hφ, hm⟩ := h
  have hUO := subset_coresFree hκ hd
  have := nonempty_of_isYGraph hG hκG hUO
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let Q : R.InteriorPiece := P.reglue hκ hφ hm
  have hres := hκG.restrictOpens (U := coresFree hκ) hUO
  let κQ : Fin G.numEdges × Bool → ℝ × ℂ → Q.space.carrier :=
    fun x => opensLift (coresFree hκ) (κG x)
  obtain ⟨R', hR'⟩ := R.exists_isSurgeryAlong Q (κ := κQ) hres.isFramedTubes
  exact ⟨R', ⟨Q, _, isYGraph_restrictOpens hG hκG hUO, _, κQ, hres, hR'⟩,
    IsSurgeryAlong.sum_reglue hκ hφ hm hκG.isFramedTubes
      (fun x y q hq q' hq' e => hd x q hq (e ▸ hκG.apply_mem y q'.1
        (mem_ball_zero_iff.1 hq'.2).le)) hR'⟩

/-- **Surgery along disjoint Y-graphs is a sequence of surgeries along single Y-graphs.** -/
theorem IsSurgeryAlong.reflTransGen {k : ℕ}
    {G : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin k → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hR : M.IsSurgeryAlong P (fun x : (Σ i, Fin (G i).numEdges × Bool) => κ x.1 x.2) R) :
    Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) (Quot.mk _ M) (Quot.mk _ R) := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  induction k generalizing R with
  | zero =>
    have h0 : M.IsSurgeryAlong P (fun x : (Σ i, Fin (G i).numEdges × Bool) => κ x.1 x.2) M :=
      isSurgeryRelBoundary_self_of_isEmpty _ _
    rw [Quot.sound (h0.equivalent_of_isFramedTubes
      (isFramedTubes_sigma (fun i => (hG i).2) hd) hR)]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hG' := fun i : Fin k => hG i.castSucc
    have hd' : Pairwise fun i j : Fin k => Disjoint (U i.castSucc) (U j.castSucc) :=
      fun i j hij => hd fun e => hij (Fin.castSucc_injective k e)
    have hκ' := isFramedTubes_sigma (fun i => (hG' i).2) hd'
    obtain ⟨R₁, hR₁⟩ := M.exists_isSurgeryAlong P hκ'
    obtain ⟨R₂, hY, hR₂⟩ := hR₁.exists_isYGraphSurgery hκ' (hG (Fin.last k)).1
      (hG (Fin.last k)).2 fun x q hq hU => disjoint_left.1 (hd (Fin.castSucc_ne_last x.1))
        ((hG' x.1).2.apply_mem x.2 q.1 (mem_ball_zero_iff.1 hq.2).le) hU
    let e : (Σ i : Fin k, Fin (G i.castSucc).numEdges × Bool) ⊕
        (Fin (G (Fin.last k)).numEdges × Bool) → Σ i, Fin (G i).numEdges × Bool :=
      Sum.elim (fun x => ⟨x.1.castSucc, x.2⟩) fun x => ⟨Fin.last k, x⟩
    have he : Function.Bijective e := by
      refine ⟨?_, fun ⟨i, x⟩ => ?_⟩
      · rintro (⟨i, x⟩ | x) (⟨j, y⟩ | y) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
          obtain rfl := Fin.castSucc_injective k h1
          rw [eq_of_heq h2]
        · exact absurd (Sigma.mk.inj_iff.1 h).1 (Fin.castSucc_ne_last i)
        · exact absurd (Sigma.mk.inj_iff.1 h).1.symm (Fin.castSucc_ne_last j)
        · rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2]
      · rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
        exacts [⟨Sum.inl ⟨j, x⟩, rfl⟩, ⟨Sum.inr x, rfl⟩]
    have hR₂' : M.IsSurgeryAlong P (fun x : (Σ i, Fin (G i).numEdges × Bool) => κ x.1 x.2) R₂ := by
      let u := Equiv.ofBijective e he
      have hx : (fun z => P.map ∘ κ (e z).1 (e z).2) = fun z => P.map ∘
          Sum.elim (fun x : (Σ i : Fin k, Fin (G i.castSucc).numEdges × Bool) =>
            κ x.1.castSucc x.2) (κ (Fin.last k)) z :=
        funext fun z => by cases z <;> rfl
      have h := IsSurgeryRelBoundary.reindex u.symm (κ := fun z => P.map ∘ κ (e z).1 (e z).2)
        (m := M.param) (m' := R₂.param) (by rw [hx]; exact hR₂)
      have hu : ∀ i, e (u.symm i) = i := u.apply_symm_apply
      have hκu : (fun i : (Σ i, Fin (G i).numEdges × Bool) => P.map ∘ κ i.1 i.2) =
          fun i => P.map ∘ κ (e (u.symm i)).1 (e (u.symm i)).2 := funext fun i =>
        (congrArg (fun z : (Σ i, Fin (G i).numEdges × Bool) => P.map ∘ κ z.1 z.2) (hu i)).symm
      show IsSurgeryRelBoundary (fun i : (Σ i, Fin (G i).numEdges × Bool) => P.map ∘ κ i.1 i.2) _ _
      rw [hκu]
      exact h
    rw [← Quot.sound (hR₂'.equivalent_of_isFramedTubes
      (isFramedTubes_sigma (fun i => (hG i).2) hd) hR)]
    exact (ih (R := R₁) hG' hd' hR₁).tail ⟨R₁, R₂, rfl, rfl, hY⟩

end Cobordism

end FiniteTypeFoundations

end
