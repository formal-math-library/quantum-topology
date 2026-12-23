/-
The lift of a finite triangulation to its universal cover.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedComplex
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Walks

/-!
# The universal cover of a triangulated space as a lifted complex

For a finite complex with path connected realisation the edge loops at a vertex are a universal
cocycle on its edges and triangles, so their lift is the combinatorial universal cover: simply
connected, connected, with the fundamental group as deck group.

## Main definitions and results

* `FinePattern.smallFaces`, `FinePattern.edgeLabel`.
* `FinePattern.isUniversalCocycle_edgeLabel`.
* `FinePattern.reflTransGen_liftFaces`: the lift is connected.
-/

open NormalSurfaces.EdgeGroup

namespace FinePattern

variable {ι : Type} (K : AbstractSimplicialComplex ι)

/-- The edges and triangles of a complex. -/
def smallFaces : Set (Finset ι) := {s | s ∈ K.faces ∧ (s.card = 2 ∨ s.card = 3)}

/-- The edges and triangles contain the edges of their triangles. -/
theorem isClosedComplex_smallFaces : IsClosedComplex (smallFaces K) :=
  fun _ ht _ _ he h2 => ⟨(K.isRelLowerSet_faces ht.1).2 he
    (Finset.card_pos.1 (h2 ▸ Nat.two_pos)), .inl h2⟩

variable [Fintype ι] (i₀ : ι)

/-- The loop of an edge at the vertex `i₀`. -/
noncomputable def edgeLabel (a c : ι) : FundamentalGroup K.stdRealization (K.vertex i₀) :=
  toFundamentalGroup K (K.vertex i₀) (PresentedGroup.of (a, c))

/-- The transport of loops, as a homomorphism into the edge group. -/
private noncomputable def loopTransport :
    FundamentalGroup K.stdRealization (K.vertex i₀) →* Presentation K where
  toFun g := _root_.Quotient.liftOn g (fun γ => (edgeTransport K).toFun γ.symm)
    fun _ _ h => (edgeTransport K).map_homotopic h.symm₂
  map_one' := by
    show (edgeTransport K).toFun (Path.refl _).symm = 1
    rw [Path.refl_symm, (edgeTransport K).map_refl]
  map_mul' g h := by
    induction g using Path.Homotopic.Quotient.ind
    induction h using Path.Homotopic.Quotient.ind
    rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans]
    show (edgeTransport K).toFun (Path.trans _ _).symm = _
    rw [Path.trans_symm, (edgeTransport K).map_trans]
    rfl

private theorem toFundamentalGroup_edgeTransport (γ : Path (K.vertex i₀) (K.vertex i₀)) :
    toFundamentalGroup K (K.vertex i₀) ((edgeTransport K).toFun γ) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := by
  obtain ⟨c, hc₁, hc⟩ := exists_baseTransport_eq K (K.vertex i₀)
  rw [← baseTransport_loop, hc γ, hc₁, inv_one, one_mul, mul_one]

/-- The transport undoes the edge loops on transports of loops. -/
private theorem loopTransport_toFundamentalGroup (γ : Path (K.vertex i₀) (K.vertex i₀)) :
    loopTransport K i₀ (toFundamentalGroup K (K.vertex i₀) ((edgeTransport K).toFun γ)) =
      (edgeTransport K).toFun γ := by
  rw [toFundamentalGroup_edgeTransport, FundamentalGroup.inv_def]
  show loopTransport K i₀ (Path.Homotopic.Quotient.mk γ.symm) = _
  show (edgeTransport K).toFun γ.symm.symm = _
  rw [Path.symm_symm]

/-- The edge loops undo the transport. -/
private theorem toFundamentalGroup_loopTransport
    (g : FundamentalGroup K.stdRealization (K.vertex i₀)) :
    toFundamentalGroup K (K.vertex i₀) (loopTransport K i₀ g) = g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    show toFundamentalGroup K (K.vertex i₀) ((edgeTransport K).toFun γ.symm) = _
    rw [toFundamentalGroup_edgeTransport, FundamentalGroup.inv_def]
    exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm γ)

variable [DecidableEq ι]

/-- The edge loops form a cocycle. -/
theorem isCocycle_edgeLabel : IsCocycle (smallFaces K) (edgeLabel K i₀) where
  mul_symm a c _ h := by
    have ha : a ∈ ({a, c} : Finset ι) := Finset.mem_insert_self a _
    rw [edgeLabel, edgeLabel, ← map_mul, of_mul_of h.1 ha (by simp) ha, of_self, map_one]
  triangle a c d _ _ _ h := by
    have ha : a ∈ ({a, c, d} : Finset ι) := Finset.mem_insert_self a _
    have hd : d ∈ ({a, c, d} : Finset ι) := by simp
    rw [edgeLabel, edgeLabel, edgeLabel, ← map_mul, of_mul_of h.1 ha (by simp) hd, ← map_mul,
      of_mul_of h.1 ha hd ha, of_self, map_one]

/-- **The edge loops are a universal cocycle.** -/
theorem isUniversalCocycle_edgeLabel [PathConnectedSpace K.stdRealization] :
    IsUniversalCocycle (smallFaces K) (edgeLabel K i₀) := by
  classical
  refine { toIsCocycle := isCocycle_edgeLabel K i₀, exists_hom := fun H _ N hN => ?_ }
  let N' : ι × ι → H := fun p =>
    if p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset ι) ∈ smallFaces K then N p.1 p.2 else 1
  have hsmall : ∀ {s}, s ∈ K.faces → ∀ {t : Finset ι}, t ⊆ s → (t.card = 2 ∨ t.card = 3) →
      t ∈ smallFaces K := fun hs _ ht hc =>
    ⟨(K.isRelLowerSet_faces hs).2 ht (Finset.card_pos.1 (by omega)), hc⟩
  have hpair : ∀ {s}, s ∈ K.faces → ∀ {u w}, u ∈ s → w ∈ s → u ≠ w →
      ({u, w} : Finset ι) ∈ smallFaces K := fun hs _ _ hu hw h =>
    hsmall hs (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))
      (.inl (Finset.card_pair h))
  have hself : ∀ u, N' (u, u) = 1 := fun u => if_neg fun h => h.1 rfl
  have hedge : ∀ {u w}, u ≠ w → ({u, w} : Finset ι) ∈ smallFaces K → N' (u, w) = N u w :=
    fun h₁ h₂ => if_pos ⟨h₁, h₂⟩
  have hrel : ∀ r ∈ edgeRels K, FreeGroup.lift N' r = 1 := by
    rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, s, hs, hi, hj, hk⟩)
    · rw [FreeGroup.lift_apply_of]
      exact if_neg fun h => hno ⟨{i, j}, h.2.1, by simp, by simp⟩
    · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, mul_inv_eq_one]
      rcases eq_or_ne i j with rfl | hij
      · rw [hself, one_mul]
      rcases eq_or_ne j k with rfl | hjk
      · rw [hself, mul_one]
      rcases eq_or_ne i k with rfl | hik
      · rw [hself, hedge hij (hpair hs hi hj hij), hedge hjk (hpair hs hj hi hjk)]
        exact hN.mul_symm _ _ hij (hpair hs hi hj hij)
      rw [hedge hij (hpair hs hi hj hij), hedge hjk (hpair hs hj hk hjk),
        hedge hik (hpair hs hi hk hik)]
      have h3 := hN.triangle i j k hij hjk hik (hsmall hs (by
        simp [Finset.insert_subset_iff, hi, hj, hk]) (.inr (by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk])))
      rw [mul_eq_one_iff_eq_inv.1 h3, inv_eq_of_mul_eq_one_left
        (hN.mul_symm i k hik (hpair hs hi hk hik))]
  let Ψ : Presentation K →* H := PresentedGroup.toGroup hrel
  let F := toFundamentalGroup K (K.vertex i₀)
  let ρ : ι → Presentation K := fun v =>
    (edgeTransport K).toFun (PathConnectedSpace.somePath (K.vertex i₀) (K.vertex v))
  refine ⟨Ψ.comp (loopTransport K i₀),
    fun v => (Ψ (loopTransport K i₀ (F (ρ v))))⁻¹ * Ψ (ρ v), fun a c hne hac => ?_, ?_⟩
  · have hseg := K.lineMap_vertex_vertex_mem_realization hac.1 (i := a) (j := c) (by simp) (by simp)
    have hline := edgeTransport_linePath K hac.1 (i := a) (j := c) (by simp) (by simp) hseg
    set pa := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex a)
    set pc := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex c)
    have hinv : (edgeTransport K).toFun pc.symm = (ρ c)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← (edgeTransport K).map_trans,
        (edgeTransport K).map_homotopic ⟨(Path.Homotopy.reflSymmTrans pc).symm⟩,
        (edgeTransport K).map_refl]
    have hloop := loopTransport_toFundamentalGroup K i₀
      ((pa.trans (K.linePath _ _ hseg)).trans pc.symm)
    rw [(edgeTransport K).map_trans, (edgeTransport K).map_trans, hline, hinv] at hloop
    have h := congrArg Ψ hloop
    simp only [map_mul, map_inv] at h
    have hN' : Ψ (PresentedGroup.of (a, c)) = N a c :=
      (PresentedGroup.toGroup.of hrel).trans (hedge hne hac)
    simp only [MonoidHom.comp_apply, mul_inv_rev, inv_inv]
    rw [← hN']
    calc Ψ (PresentedGroup.of (a, c))
        = (Ψ (ρ a))⁻¹ * (Ψ (ρ a) * Ψ (PresentedGroup.of (a, c)) * (Ψ (ρ c))⁻¹) * Ψ (ρ c) := by
          group
      _ = _ := by rw [← h]; group; rfl
  · intro r hr g
    have hcomp : r.comp Ψ = F := by
      refine PresentedGroup.ext fun q => ?_
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of hrel]
      by_cases hq : q.1 ≠ q.2 ∧ ({q.1, q.2} : Finset ι) ∈ smallFaces K
      · exact (congrArg r (if_pos hq)).trans (hr q.1 q.2 hq.1 hq.2)
      · refine ((congrArg r (if_neg hq)).trans (map_one r)).trans ?_
        by_cases he : q.1 = q.2
        · rw [show (PresentedGroup.of q : Presentation K) = 1 from by
            rw [show q = (q.1, q.1) from Prod.ext rfl he.symm, of_self], map_one]
        · rw [show (PresentedGroup.of q : Presentation K) = 1 from PresentedGroup.one_of_mem
            (rels := edgeRels K) (.inl ⟨q.1, q.2, rfl, fun ⟨s, hs, h1, h2⟩ =>
              hq ⟨he, hpair hs h1 h2 he⟩⟩), map_one]
    exact (DFunLike.congr_fun hcomp (loopTransport K i₀ g)).trans
      (toFundamentalGroup_loopTransport K i₀ g)

open scoped Classical in
/-- The lifted edges. -/
def LiftEdge (v w : FundamentalGroup K.stdRealization (K.vertex i₀) × ι) : Prop :=
  ({v, w} : Finset _) ∈ liftFaces (smallFaces K) (edgeLabel K i₀)

/-- A walk lifts from each lift of its first vertex. -/
private theorem reflTransGen_walk :
    ∀ (a : ι) (l : List ι) (g : FundamentalGroup K.stdRealization (K.vertex i₀)),
      (a :: l).IsChain (InFace K.faces) → Relation.ReflTransGen (LiftEdge K i₀) (g, a)
        (g * toFundamentalGroup K (K.vertex i₀) (walkVal K a l),
          (a :: l).getLast (List.cons_ne_nil _ _))
  | a, [], g, _ => by simpa [walkVal] using Relation.ReflTransGen.refl
  | a, b :: l, g, hl => by
    classical
    obtain ⟨⟨s, hs, ha, hb⟩, hl'⟩ := List.isChain_cons_cons.1 hl
    rw [List.getLast_cons_cons, walkVal, map_mul, ← mul_assoc]
    refine Relation.ReflTransGen.trans ?_ (reflTransGen_walk b l _ hl')
    rcases eq_or_ne a b with rfl | hne
    · rw [of_self, map_one, mul_one]
    · refine .single ?_
      exact pair_mem_liftFaces (isCocycle_edgeLabel K i₀) hne
        ⟨(K.isRelLowerSet_faces hs).2 (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
          (Finset.insert_nonempty _ _), .inl (Finset.card_pair hne)⟩ g

/-- **The lift is connected.** -/
theorem reflTransGen_liftFaces [PathConnectedSpace K.stdRealization]
    (v w : FundamentalGroup K.stdRealization (K.vertex i₀) × ι) :
    Relation.ReflTransGen (LiftEdge K i₀) v w := by
  classical
  set F := toFundamentalGroup K (K.vertex i₀)
  have : Std.Symm (LiftEdge K i₀) := ⟨fun a c h => by
    unfold LiftEdge at h ⊢
    rwa [Finset.pair_comm]⟩
  have key : ∀ {x y : K.stdRealization} (γ : Path x y)
      (g : FundamentalGroup K.stdRealization (K.vertex i₀)),
      Relation.ReflTransGen (LiftEdge K i₀) (g, starVertex K x)
        (g * F ((edgeTransport K).toFun γ), starVertex K y) := by
    intro x y γ g
    obtain ⟨l, hl, hlast, hval⟩ := exists_walk (K := K) Set.Subset.rfl γ fun t => by
      obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp (γ t).2
      exact ⟨s, hs, h⟩
    rw [hval, ← hlast]
    exact reflTransGen_walk K i₀ _ l g hl
  have base : ∀ u, Relation.ReflTransGen (LiftEdge K i₀) (1, i₀) u := by
    rintro ⟨g, i⟩
    have h₀ := key ((PathConnectedSpace.somePath (K.vertex i₀) (K.vertex i))) 1
    rw [starVertex_vertex, starVertex_vertex, one_mul] at h₀
    set q := F ((edgeTransport K).toFun (PathConnectedSpace.somePath (K.vertex i₀) (K.vertex i)))
    obtain ⟨γ, hγ⟩ : ∃ γ : Path (K.vertex i₀) (K.vertex i₀),
        F ((edgeTransport K).toFun γ) = g * q⁻¹ := by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (g * q⁻¹)
      refine ⟨γ.symm, ?_⟩
      rw [show (edgeTransport K).toFun γ.symm = loopTransport K i₀ (g * q⁻¹) from hγ ▸ rfl,
        toFundamentalGroup_loopTransport]
    have h₁ := key γ 1
    rw [starVertex_vertex, one_mul, hγ] at h₁
    have h₂ := key ((PathConnectedSpace.somePath (K.vertex i₀) (K.vertex i))) (g * q⁻¹)
    rw [starVertex_vertex, starVertex_vertex, inv_mul_cancel_right] at h₂
    exact h₁.trans h₂
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (base v)).trans (base w)

/-- Along a homomorphism two lifted vertices over one coset of the image are connected in the
lift. -/
theorem reflTransGen_liftFaces_map [PathConnectedSpace K.stdRealization] {G : Type} [Group G]
    [DecidableEq G] (j : FundamentalGroup K.stdRealization (K.vertex i₀) →* G)
    {v w : G × ι} (h : v.1⁻¹ * w.1 ∈ j.range) :
    Relation.ReflTransGen
      (fun a c => ({a, c} : Finset (G × ι)) ∈
        liftFaces (smallFaces K) fun a c => j (edgeLabel K i₀ a c)) v w := by
  classical
  obtain ⟨x, hx⟩ := h
  have hvw := (reflTransGen_liftFaces K i₀ (1, v.2) (x, w.2)).lift
    (fun u => (v.1 * j u.1, u.2))
    (p := fun a c => ({a, c} : Finset (G × ι)) ∈
      liftFaces (smallFaces K) fun a c => j (edgeLabel K i₀ a c))
    fun a c h => by simpa using image_translate_mem_liftFaces j v.1 h
  simp only [Function.onFun] at hvw
  rwa [map_one, mul_one, hx, mul_inv_cancel_left] at hvw

end FinePattern
