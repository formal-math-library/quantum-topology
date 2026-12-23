import Canon.Bordism.Higher.MappingLoop
import Canon.Lemmas.Bordism.Higher.CircleLoops
import Canon.Lemmas.Bordism.Higher.CircleTrio
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.MappingLoopClass
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for the loops of framed diffeomorphisms

A loop starts at its embedding: at time `0` its manifold is the image of the embedding and its
framing is carried there from the manifold, so both of its end points are that closed framed
manifold.  A closed framed manifold at rest is a loop of the identity class.

In dimension one, two small circles in `ℝ² × ℝ` that exchange places by half a turn about the
point between their centres are a loop of the exchange of two copies of the unit circle, a
class different from the identity, and of no loop of the identity; two circles at rest are a
loop of the identity and none of the exchange.  Three circles that turn by a third of a turn are
a loop of the diffeomorphism that sends each circle to the next, and not of its inverse: the end of
a loop is its start after the diffeomorphism.  An edge whose intervals differ at the two ends
is no loop, nor is an edge whose framing at time `0` is not the given one, nor an edge whose
manifold at time `0` is larger than the image of the embedding.  In every dimension an edge is a
loop of at most one class: the homotopy of framings, not only the diffeomorphism, is determined
by the edge up to isotopy.
-/

namespace HigherBord

namespace MappingLoopSanity

open CategoryTheory Opposite Bundle
open scoped Manifold ContDiff Simplicial

noncomputable section

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}
  {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {a : Manifold.FramedMCG hF}

/-- The time of the first vertex is `0`. -/
theorem vertex_zero_time : ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 = 0 := by
  show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0
  simp

/-! ### The class of a loop -/

/-- An edge is a loop of at most one framed mapping class, in every dimension: two framed
diffeomorphisms with a common loop are isotopic, homotopies of framings included. -/
theorem class_eq {a' : Manifold.FramedMCG hF} (h : PBordFrGamma.IsMappingLoop γ M hF j a)
    (h' : PBordFrGamma.IsMappingLoop γ M hF j a') : a = a' :=
  h.class_unique h'

/-! ### The start of a loop -/

/-- Loops are edges of the level `(1, …, 1)`. -/
theorem level_eq (h : PBordFrGamma.IsMappingLoop γ M hF j a) :
    K = fun _ => SimplexCategory.mk 1 :=
  funext fun i => SimplexCategory.ext (h.1 i)

/-- The intervals at the end of a loop are those at its start. -/
theorem intervals_eq (h : PBordFrGamma.IsMappingLoop γ M hF j a) (i : Fin n)
    (c : Fin ((K i).len + 1)) :
    (γ.1.1 i).a c (ExtSimplex.vertex 0) = (γ.1.1 i).a c (ExtSimplex.vertex 1) ∧
      (γ.1.1 i).b c (ExtSimplex.vertex 0) = (γ.1.1 i).b c (ExtSimplex.vertex 1) := by
  have e := congrArg (fun p => p.1.1 i) h.2.1
  have hv : ∀ b : Fin 2, ExtSimplex.map (SimplexCategory.δ b).toOrderHom (ExtSimplex.vertex 0) =
      ExtSimplex.vertex (b.succAbove 0) := fun b => ExtSimplex.map_vertex _ _
  have ha := congrFun (congrFun (congrArg IntSimplex.a e) c) (ExtSimplex.vertex 0)
  have hb := congrFun (congrFun (congrArg IntSimplex.b e) c) (ExtSimplex.vertex 0)
  constructor
  · refine Eq.trans ?_ (ha.trans ?_)
    · exact (congrArg ((γ.1.1 i).a c) (hv 1)).symm
    · exact congrArg ((γ.1.1 i).a c) (hv 0)
  · refine Eq.trans ?_ (hb.trans ?_)
    · exact (congrArg ((γ.1.1 i).b c) (hv 1)).symm
    · exact congrArg ((γ.1.1 i).b c) (hv 0)

/-- The embedding at which a loop starts is injective. -/
theorem injective_start (h : PBordFrGamma.IsMappingLoop γ M hF j a) : Function.Injective j := by
  obtain ⟨-, -, φ, r', J, -, -, hinj, -, h0, -⟩ := h
  intro x y e
  refine hinj 0 (Prod.ext (extendZero_injective r' ?_) ?_)
  · rw [(h0 x).1, (h0 y).1, e]
  · rw [(h0 x).2, (h0 y).2, e]

/-- At time `0` the manifold of a loop is the image of its embedding. -/
theorem mem_support_start_iff (h : PBordFrGamma.IsMappingLoop γ M hF j a)
    (p : TotalInf n 1) (hp : p.2.2 = ExtSimplex.vertex 0) :
    p ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) ↔
      ∃ x, Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) = p := by
  obtain ⟨-, -, φ, r', J, -, -, -, -, h0, -, hsupp, -⟩ := h
  rw [hsupp]
  have ht : ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 = 0 := vertex_zero_time
  constructor
  · rintro ⟨⟨s, x⟩, rfl⟩
    obtain rfl : s = ExtSimplex.vertex 0 := hp
    refine ⟨x, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
    · show extendZero r (j x).1 = extendZero r' (J ((ExtSimplex.vertex 0 : ExtSimplex 1).1 1) x).1
      rw [ht, (h0 x).1]
    · show (j x).2 = (J ((ExtSimplex.vertex 0 : ExtSimplex 1).1 1) x).2
      rw [ht, (h0 x).2]
  · rintro ⟨x, rfl⟩
    refine ⟨(ExtSimplex.vertex 0, x), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
    · show extendZero r' (J ((ExtSimplex.vertex 0 : ExtSimplex 1).1 1) x).1 = extendZero r (j x).1
      rw [ht, (h0 x).1]
    · show (J ((ExtSimplex.vertex 0 : ExtSimplex 1).1 1) x).2 = (j x).2
      rw [ht, (h0 x).2]

/-- At time `0` the framing of a loop is the framing `F` carried by its embedding. -/
theorem mem_graph_start (h : PBordFrGamma.IsMappingLoop γ M hF j a) (x : M)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((Total.toInf ((j x).1, (j x).2, (ExtSimplex.vertex 0 : ExtSimplex 1)),
        (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)),
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ γ.1.2 0 := by
  obtain ⟨-, -, φ, r', J, -, hJ, -, -, h0, -, -, -, hfr⟩ := h
  have ht : ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 = 0 := vertex_zero_time
  have hmem : 1 - ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 ∈ unitInterval := by
    rw [ht]
    exact ⟨by norm_num, by norm_num⟩
  have hf := hfr (ExtSimplex.vertex 0) hmem x v
  have hone : (⟨1 - ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1, hmem⟩ : unitInterval) = 1 :=
    Subtype.ext (by show 1 - _ = (1 : ℝ); rw [ht, sub_zero])
  rw [hone, φ.homotopy_one] at hf
  rw [ht] at hf
  have hJ0 : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J 0) m := fun m =>
    ((hJ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp) :)
  have e : ∀ m, Total.toInf ((j m).1, (j m).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) =
      Total.toInf ((J 0 m).1, (J 0 m).2, ExtSimplex.vertex 0) := fun m =>
    Prod.ext (h0 m).1.symm (Prod.ext (h0 m).2.symm rfl)
  have hj : j = padProd r' r n ∘ J 0 := funext fun m => eq_padProd_of_toInf_eq (e m)
  have hj' : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x := by
    rw [hj]
    exact (((padProd r' r n).contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp x (hJ0 x)
  have hJ' : J 0 = padProd r r' n ∘ j := funext fun m => eq_padProd_of_toInf_eq (e m).symm
  have hd : ∀ w, extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x w) =
      extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J 0) x w) := by
    intro w
    rcases le_total r r' with hle | hle
    · rw [hJ']
      exact (extendZeroProd_padProd hle n _).symm.trans
        (congrArg _ (mfderiv_padProd_comp r' hj' w).symm)
    · rw [hj]
      exact (congrArg _ (mfderiv_padProd_comp r (hJ0 x) w)).trans
        (extendZeroProd_padProd hle n _)
  have hd' := hd (F x v)
  have hp : Total.toInf ((j x).1, (j x).2, (ExtSimplex.vertex 0 : ExtSimplex 1)) =
      Total.toInf ((J 0 x).1, (J 0 x).2, ExtSimplex.vertex 0) :=
    Prod.ext (h0 x).1.symm (Prod.ext (h0 x).2.symm rfl)
  have hu : (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2) =
      (extendZero r' (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J 0) x (F x v)).1,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J 0) x (F x v)).2) := hd'
  rw [hp]
  exact hu ▸ hf

/-- Both ends of a loop are the closed framed manifold `M`. -/
theorem isClosedFramedManifold_δ (h : PBordFrGamma.IsMappingLoop γ M hF j a)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) (b : Fin 2) :
    PBordFrGamma.IsClosedFramedManifold
      ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ b γ) M F := by
  have hb : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ b γ =
      (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 1 γ := by
    match b with
    | 0 => exact h.2.1.symm
    | 1 => rfl
  rw [hb]
  obtain ⟨hK, -, φ, r', J, -, hJ, hinj, hd, h0, -, hsupp, hgap, hfr⟩ := h
  have hv : ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom (ExtSimplex.vertex 0) =
      (ExtSimplex.vertex 0 : ExtSimplex 1) := ExtSimplex.map_vertex _ _
  have ht : ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 = 0 := vertex_zero_time
  refine ⟨hK, hF, r', J 0, (hJ.comp (contMDiff_const.prodMk contMDiff_id) :), hinj 0, hd 0,
    ?_, fun x i => ?_, fun x v => ?_⟩
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1 ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) := ⟨_, hz, rfl⟩
      rw [hsupp] at hz'
      obtain ⟨⟨s, x⟩, hx⟩ := hz'
      obtain rfl : s = ExtSimplex.vertex 0 := by
        have h1 : s = ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z.1.1.2.2 :=
          congrArg (fun q : TotalInf n 1 => q.2.2) hx
        rwa [ExtSimplex.eq_vertex_zero z.1.1.2.2, hv] at h1
      have e1 := congrArg Prod.fst hx
      have e2 := congrArg (fun q : TotalInf n 1 => q.2.1) hx
      refine ⟨x, Prod.ext ?_ (Prod.ext ?_ (ExtSimplex.eq_vertex_zero _).symm)⟩
      · simpa [Total.toInf, GraphInf.map, TotalInf.map, ht] using e1
      · simpa [Total.toInf, GraphInf.map, TotalInf.map, ht] using e2
    · rintro ⟨x, rfl⟩
      have hx : (Total.toInf ((J 0 x).1, (J 0 x).2, (ExtSimplex.vertex 0 : ExtSimplex 1))) ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) := by
        rw [hsupp]
        refine ⟨(ExtSimplex.vertex 0, x), ?_⟩
        simp [ht]
      obtain ⟨z, hz, hzx⟩ := hx
      have hzx' : z.1.1 = Total.toInf ((J 0 x).1, (J 0 x).2, ExtSimplex.vertex 0) := hzx
      refine ⟨((Total.toInf ((J 0 x).1, (J 0 x).2, ExtSimplex.vertex 0), z.1.2), z.2), ?_, rfl⟩
      show GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom _ ∈ γ.1.2 0
      simp only [GraphInf.map, TotalInf.map, Total.toInf]
      rw [hv]
      convert hz using 1
      exact Prod.ext (Prod.ext hzx'.symm rfl) rfl
  · have hg := hgap (ExtSimplex.vertex 0) x i
    rw [ht] at hg
    show (γ.1.1 i).b 0 (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom _) < _ ∧
      _ < (γ.1.1 i).a _ (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom _)
    rw [hv]
    exact hg
  · have hmem : 1 - ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1 ∈ unitInterval := by
      rw [ht]
      exact ⟨by norm_num, by norm_num⟩
    have hf := hfr (ExtSimplex.vertex 0) hmem x v
    have hone : (⟨1 - ((ExtSimplex.vertex 0 : ExtSimplex 1)).1 1, hmem⟩ : unitInterval) = 1 :=
      Subtype.ext (by show 1 - _ = (1 : ℝ); rw [ht, sub_zero])
    rw [hone, φ.homotopy_one, ht] at hf
    show GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom _ ∈ γ.1.2 0
    simp only [GraphInf.map, TotalInf.map, Total.toInf]
    rw [hv]
    exact hf

/-- A closed framed manifold at rest is a loop of the identity class. -/
theorem exists_isMappingLoop_σ (hF : Manifold.IsTangentFraming F)
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
      PBordFrGamma.IsMappingLoop ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) M hF j
        1 := by
  obtain ⟨hK, -, r, j, hj, hinj, hd, hsupp, hgap, hfr⟩ := h
  have hv : ∀ s : ExtSimplex 1,
      ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s = ExtSimplex.vertex 0 :=
    fun s => ExtSimplex.eq_vertex_zero _
  refine ⟨r, j, hK, ?_, 1, r, fun _ => j, rfl, hj.comp contMDiff_snd, fun _ => hinj,
    fun _ => hd, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_, fun s x i => ?_, fun s _ x v => ?_⟩
  · have h0 : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 1
        ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) = p :=
      ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ
        (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) (i := (0 : Fin 1))) p
    have h1 : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 0
        ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) = p :=
      ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self
        (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) (i := (0 : Fin 1))) p
    exact h0.trans h1.symm
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom z).1.1 ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) := ⟨_, hz, rfl⟩
      rw [hsupp] at hz'
      obtain ⟨x, hx⟩ := hz'
      refine ⟨(z.1.1.2.2, x), ?_⟩
      exact Prod.ext (congrArg Prod.fst hx :)
        (Prod.ext (congrArg (fun q : TotalInf n 0 => q.2.1) hx :) rfl)
    · rintro ⟨⟨s, x⟩, rfl⟩
      have hx : Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) := hsupp ▸ ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hx
      have hzx' : z.1.1 = Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) := hzx
      refine ⟨((Total.toInf ((j x).1, (j x).2, s), z.1.2), z.2), ?_, rfl⟩
      show GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom _ ∈ p.1.2 0
      simp only [GraphInf.map, TotalInf.map, Total.toInf]
      rw [hv]
      convert hz using 1
      exact Prod.ext (Prod.ext hzx'.symm rfl) rfl
  · show (p.1.1 i).b 0 (ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s) < _ ∧
      _ < (p.1.1 i).a _ (ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s)
    rw [hv]
    exact hgap x i
  · show GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom _ ∈ p.1.2 0
    simp only [GraphInf.map, TotalInf.map, Total.toInf]
    rw [hv]
    exact hfr x v

/-! ### Two circles -/

/-- Two circles exchanging places by half a turn are a loop of the exchange. -/
theorem isMappingLoop_swap :
    PBordFrGamma.IsMappingLoop swapMotion.edge CirclePair
      (isTangentFraming_circlePairFraming CircleWeight.one) (stillMotion.map 0)
      (QuotientGroup.mk (circlePairSwap CircleWeight.one)) :=
  ⟨fun _ => rfl, swapMotion_δ_eq, circlePairSwap CircleWeight.one, 2, swapMotion.map, rfl,
    swapMotion.contMDiff_map, swapMotion.injective_map, swapMotion.injective_mfderiv_map,
    fun x => by rw [swapMotion_map_zero]; exact ⟨rfl, rfl⟩, swapMotion_map_one,
    swapMotion.support_edge, fun s x i => swapMotion.edge_gap s _ x i,
    fun s _ x v => swapMotion.mem_edge s x v⟩

/-- Two circles at rest are a loop of the identity. -/
theorem isMappingLoop_still :
    PBordFrGamma.IsMappingLoop stillMotion.edge CirclePair
      (isTangentFraming_circlePairFraming CircleWeight.one) (stillMotion.map 0) 1 :=
  ⟨fun _ => rfl, stillMotion_δ_eq, 1, 2, stillMotion.map, rfl,
    stillMotion.contMDiff_map, stillMotion.injective_map, stillMotion.injective_mfderiv_map,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    stillMotion.support_edge, fun s x i => stillMotion.edge_gap s _ x i,
    fun s _ x v => stillMotion.mem_edge s x v⟩

/-- Following a point along a loop of two circles whose centres keep the distance `1/4` from
the origin: the component of its image is fixed by the direction of the first centre at the
end. -/
theorem exists_sign_eq {μ : PairMotion} (hμ : ∀ t, μ.g t ^ 2 + μ.h t ^ 2 = 1 / 16)
    (hμ0 : μ.g 0 = 1 / 4) (hμ1 : μ.h 0 = 0) (hμ2 : μ.h 1 = 0)
    {a : Manifold.FramedMCG (isTangentFraming_circlePairFraming CircleWeight.one)}
    (h : PBordFrGamma.IsMappingLoop μ.edge CirclePair (isTangentFraming_circlePairFraming CircleWeight.one)
      (stillMotion.map 0) a) :
    ∃ φ : Manifold.FramedDiffeo (isTangentFraming_circlePairFraming CircleWeight.one),
      QuotientGroup.mk φ = a ∧
        ∀ x, 0 < μ.g 1 * (circlePairSign (φ.toHomeomorph x) * circlePairSign x) := by
  obtain ⟨-, -, φ, r', J, hφ, hJ, -, -, h0, h1, hsupp, -⟩ := h
  refine ⟨φ, hφ, fun x => ?_⟩
  have hcoord : ∀ i : ℕ, Continuous fun v : (Fin r' → ℝ) × (Fin 1 → ℝ) =>
      extendZero r' v.1 i := fun i => by
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  have hJc : Continuous fun t => J t x :=
    hJ.continuous.comp (continuous_id.prodMk continuous_const)
  let q : ℝ → ℝ := fun t =>
    μ.g t * extendZero r' (J t x).1 0 + μ.h t * extendZero r' (J t x).1 1
  have hq : Continuous q :=
    (μ.contDiff_g.continuous.mul ((hcoord 0).comp hJc)).add
      (μ.contDiff_h.continuous.mul ((hcoord 1).comp hJc))
  have hne : ∀ t, q t ≠ 0 := by
    intro t hqt
    have hmem : Total.toInf ((J t x).1, (J t x).2, ExtSimplex.segment t) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (μ.edge.1.2 0) := by
      rw [hsupp]
      refine ⟨(ExtSimplex.segment t, x), ?_⟩
      simp [ExtSimplex.segment_val]
    rw [μ.support_edge] at hmem
    obtain ⟨⟨s, z⟩, hz⟩ := hmem
    obtain rfl : s = ExtSimplex.segment t := congrArg (fun q : TotalInf 1 1 => q.2.2) hz
    have e0 := congrFun (congrArg Prod.fst hz) 0
    have e1 := congrFun (congrArg Prod.fst hz) 1
    have hu := abs_le.1 (abs_circleRel_fst_le (circlePairPoint z))
    have hgt : μ.g t ^ 2 + μ.h t ^ 2 = 1 / 16 := hμ t
    simp [Total.toInf, PairMotion.map, circlePairMap, circleAt_apply, extendZero,
      ExtSimplex.segment_val] at e0 e1
    have hq' : μ.g t * extendZero r' (J t x).1 0 + μ.h t * extendZero r' (J t x).1 1 = 0 := hqt
    simp only [extendZero] at hq'
    rw [← e0, ← e1] at hq'
    have hg1 : |μ.g t| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (μ.h t)])
      (by norm_num)
    have hg2 := abs_le.1 hg1
    have hu' : -(1 / 8) ≤ (circleEmbedding (circlePairPoint z)).1 0 ∧
        (circleEmbedding (circlePairPoint z)).1 0 ≤ 1 / 8 := hu
    cases z <;> simp [circlePairSign] at hq' <;> nlinarith
  have hval : ∀ (t : ℝ) (z : CirclePair), μ.h t = 0 →
      extendZero r' (J t x).1 = extendZero 2 (stillMotion.map 0 z).1 →
      0 < q t * (μ.g t * circlePairSign z) := by
    intro t z ht e
    have hu := abs_le.1 (abs_circleRel_fst_le (circlePairPoint z))
    have hu' : -(1 / 8) ≤ (circleEmbedding (circlePairPoint z)).1 0 ∧
        (circleEmbedding (circlePairPoint z)).1 0 ≤ 1 / 8 := hu
    have hg : μ.g t ^ 2 = 1 / 16 := by
      have := hμ t
      rw [ht] at this
      linarith
    show 0 < (μ.g t * extendZero r' (J t x).1 0 + μ.h t * extendZero r' (J t x).1 1) *
      (μ.g t * circlePairSign z)
    rw [ht, e]
    cases z <;>
      simp [PairMotion.map, circlePairMap, circleAt_apply, extendZero, stillMotion,
        circlePairSign, circlePairPoint] at hu' ⊢ <;> nlinarith
  have p0 := hval 0 x hμ1 (h0 x).1
  have p1 := hval 1 (φ.toHomeomorph x) hμ2 (by rw [h1]; exact (h0 _).1)
  have hsame : 0 < q 0 * q 1 := by
    rcases lt_or_gt_of_ne (hne 0) with a0 | a0 <;> rcases lt_or_gt_of_ne (hne 1) with a1 | a1
    · exact mul_pos_of_neg_of_neg a0 a1
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hq.continuousOn ⟨a0.le, a1.le⟩
      exact absurd ht (hne t)
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hq.continuousOn ⟨a1.le, a0.le⟩
      exact absurd ht (hne t)
    · exact mul_pos a0 a1
  have hprod : 0 < (q 0 * q 1) * (μ.g 0 * (μ.g 1 *
      (circlePairSign (φ.toHomeomorph x) * circlePairSign x))) := by
    have := mul_pos p0 p1
    linarith [this]
  rw [hμ0] at hprod
  have := (pos_iff_pos_of_mul_pos hprod).1 hsame
  linarith

/-- The exchange of two circles is not isotopic to the identity. -/
theorem mk_circlePairSwap_ne_one :
    (QuotientGroup.mk (circlePairSwap CircleWeight.one) :
      Manifold.FramedMCG (isTangentFraming_circlePairFraming CircleWeight.one)) ≠ 1 := fun h => by
  have := circlePairSign_eq_of_mk_eq CircleWeight.one (ψ := 1) h
    (Sum.inl (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1))
  change circlePairSign (Sum.inr _) = circlePairSign (Sum.inl _) at this
  norm_num [circlePairSign] at this

/-- Two circles at rest are not a loop of the exchange. -/
theorem not_isMappingLoop_still_swap :
    ¬ PBordFrGamma.IsMappingLoop stillMotion.edge CirclePair
      (isTangentFraming_circlePairFraming CircleWeight.one) (stillMotion.map 0)
      (QuotientGroup.mk (circlePairSwap CircleWeight.one)) := fun h => by
  obtain ⟨φ, hφ, hs⟩ := exists_sign_eq (μ := stillMotion)
    (fun t => by norm_num [stillMotion]) rfl rfl rfl h
  let x : CirclePair := Sum.inl (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)
  have h1 : circlePairSign (φ.toHomeomorph x) = -1 :=
    circlePairSign_eq_of_mk_eq CircleWeight.one hφ x
  have h2 := hs x
  rw [h1] at h2
  norm_num [x, circlePairSign, stillMotion] at h2

/-- Two circles exchanging places are not a loop of the identity. -/
theorem not_isMappingLoop_swap_one :
    ¬ PBordFrGamma.IsMappingLoop swapMotion.edge CirclePair
      (isTangentFraming_circlePairFraming CircleWeight.one) (stillMotion.map 0) 1 := fun h => by
  obtain ⟨φ, hφ, hs⟩ := exists_sign_eq (μ := swapMotion)
    (fun t => by
      have := Real.sin_sq_add_cos_sq (Real.pi * t)
      show (Real.cos (Real.pi * t) / 4) ^ 2 + (Real.sin (Real.pi * t) / 4) ^ 2 = 1 / 16
      linarith)
    (by simp [swapMotion]) (by simp [swapMotion]) (by simp [swapMotion]) h
  let x : CirclePair := Sum.inl (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)
  have h1 : circlePairSign (φ.toHomeomorph x) = 1 :=
    circlePairSign_eq_of_mk_eq CircleWeight.one (ψ := 1) hφ x
  have h2 := hs x
  rw [h1] at h2
  norm_num [x, circlePairSign, swapMotion] at h2

/-- Two circles are not a loop of one circle: the manifold at time `0` is exactly the image of
the embedding. -/
theorem not_isMappingLoop_still_circle
    (a : Manifold.FramedMCG (isTangentFraming_circleWeightFraming CircleWeight.one)) :
    ¬ PBordFrGamma.IsMappingLoop stillMotion.edge UnitCircle
      (isTangentFraming_circleWeightFraming CircleWeight.one) (circleAt (1 / 4) 0) a := fun h => by
  let y : UnitCircle := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  let p : TotalInf 1 1 := Total.toInf
    ((stillMotion.map 0 (Sum.inr y)).1, (stillMotion.map 0 (Sum.inr y)).2, ExtSimplex.vertex 0)
  have hp : p ∈ GraphInf.support (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (stillMotion.edge.1.2 0) := by
    rw [stillMotion.support_edge]
    exact ⟨(ExtSimplex.vertex 0, Sum.inr y), rfl⟩
  obtain ⟨x, hx⟩ := (mem_support_start_iff h p rfl).1 hp
  have e0 := congrFun (congrArg Prod.fst hx) 0
  simp [p, Total.toInf, PairMotion.map, circlePairMap, circleAt_apply, extendZero, stillMotion,
    circlePairSign, circlePairPoint] at e0
  have h1 := abs_le.1 (abs_circleRel_fst_le x)
  have h2 := abs_le.1 (abs_circleRel_fst_le y)
  have h1' : -(1 / 8) ≤ (circleEmbedding x).1 0 ∧ (circleEmbedding x).1 0 ≤ 1 / 8 := h1
  have h2' : -(1 / 8) ≤ (circleEmbedding y).1 0 ∧ (circleEmbedding y).1 0 ≤ 1 / 8 := h2
  have h3 : (circleEmbedding y).1 0 = 1 / 8 := by
    simp [y, circleEmbedding, circleScale]
  linarith

/-! ### Three circles -/

/-- Three circles that turn by a third of a turn are a loop of the permutation that sends each
circle to the next one. -/
theorem isMappingLoop_turn :
    PBordFrGamma.IsMappingLoop trioEdge CircleTrio isTangentFraming_trioFraming (trioMap 0)
      (QuotientGroup.mk (trioPerm (finRotate 3))) :=
  ⟨fun _ => rfl, trioEdge_δ_eq, trioPerm (finRotate 3), 2, trioMap, rfl, contMDiff_trioMap,
    injective_trioMap, injective_mfderiv_trioMap, fun _ => ⟨rfl, rfl⟩, trioMap_one,
    support_trioEdge, fun s x i => trioEdge_gap s _ x i, fun s _ x v => mem_trioEdge s x v⟩

/-- Three circles that turn by a third of a turn are no loop of the permutation that sends each
circle to the one before: the end of a loop is its start after the diffeomorphism, not before
it. -/
theorem not_isMappingLoop_turn_back :
    ¬ PBordFrGamma.IsMappingLoop trioEdge CircleTrio isTangentFraming_trioFraming (trioMap 0)
      (QuotientGroup.mk (trioPerm (finRotate 3).symm)) := fun h =>
  absurd (mk_trioPerm_injective (class_eq isMappingLoop_turn h)) (by decide)

/-! ### One circle -/

/-- A constant map is not the start of a loop. -/
theorem not_isMappingLoop_still_const
    (a : Manifold.FramedMCG (isTangentFraming_circlePairFraming CircleWeight.one)) :
    ¬ PBordFrGamma.IsMappingLoop stillMotion.edge CirclePair
      (isTangentFraming_circlePairFraming CircleWeight.one) (fun _ => (0 : (Fin 2 → ℝ) × (Fin 1 → ℝ))) a :=
  fun h => Sum.inl_ne_inr (injective_start h (a₁ := Sum.inl
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)) (a₂ := Sum.inr
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)) rfl)

/-- A circle at rest is a loop of the identity. -/
theorem isMappingLoop_stillCircle :
    PBordFrGamma.IsMappingLoop
      (stillCircleEdge CircleWeight.one restIntervals restIntervals_b_zero restIntervals_a_one)
      UnitCircle (isTangentFraming_circleWeightFraming CircleWeight.one) (circleAt 0 0) 1 :=
  ⟨fun _ => rfl, stillCircleEdge_δ_eq _, 1, 2, fun _ => circleAt 0 0, rfl,
    (contMDiff_circleAt 0 0).comp contMDiff_snd, fun _ => injective_circleAt 0 0,
    fun _ => injective_mfderiv_circleAt 0 0, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    support_stillCircleEdge _ (fun _ => id) fun _ => Function.surjective_id,
    fun s x i => stillCircleEdge_gap _ s x i,
    fun s _ x v => (mem_circlesEdge_iff _).2 ⟨(), circleTriple_circleAt _ 0 0 x v s⟩⟩

/-- An edge over a circle at rest whose intervals at the end differ from those at the start is
no loop, of any class and from any embedding: it joins two different bordisms. -/
theorem not_isMappingLoop_drift {r : ℕ} (j : UnitCircle → (Fin r → ℝ) × (Fin 1 → ℝ))
    (a : Manifold.FramedMCG (isTangentFraming_circleWeightFraming CircleWeight.one)) :
    ¬ PBordFrGamma.IsMappingLoop
      (stillCircleEdge CircleWeight.one driftIntervals driftIntervals_b_zero
        driftIntervals_a_one) UnitCircle (isTangentFraming_circleWeightFraming CircleWeight.one) j a := fun h => by
  have e : driftIntervals.b 1 (ExtSimplex.vertex 0) = driftIntervals.b 1 (ExtSimplex.vertex 1) :=
    (intervals_eq h 0 1).2
  simp [driftIntervals, ExtSimplex.vertex] at e

/-- A circle at rest whose framing at time `0` is the given one turned by half a turn is no
loop starting at the embedding, of any class: the start of a loop carries the given framing
itself. -/
theorem not_isMappingLoop_turned (a : Manifold.FramedMCG (isTangentFraming_circleWeightFraming expWeight)) :
    ¬ PBordFrGamma.IsMappingLoop
      (stillCircleEdge expWeightTurned restIntervals restIntervals_b_zero restIntervals_a_one)
      UnitCircle (isTangentFraming_circleWeightFraming expWeight) (circleAt 0 0) a := fun h => by
  let y : UnitCircle := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  have hy := mem_graph_start h y (EuclideanSpace.single 0 1)
  obtain ⟨-, -, -, -, -, -, e⟩ := (mem_circlesEdge_iff _).1 hy
  obtain ⟨-, -, -, -, -, e'⟩ := circleTriple_circleAt expWeight 0 0 y
    (EuclideanSpace.single 0 1) (ExtSimplex.vertex 0 : ExtSimplex 1)
  simp [expWeight, expWeightTurned, restPath] at e e'
  have hp : (circleAt 0 0 y).1 0 = 1 / 8 := by
    rw [circleAt_apply]
    simp [y, circleEmbedding, circleScale]
  simp [Total.toInf, extendZero, hp] at e e'
  generalize (64 : ℝ) * _ = E at e e'
  have hexp : Real.exp (-8⁻¹ : ℝ) = Real.exp 8⁻¹ := by
    have hE : E ≠ 0 := fun hE => by simp [hE] at e
    exact mul_right_cancel₀ hE (e.symm.trans e')
  norm_num [Real.exp_eq_exp] at hexp

end

end MappingLoopSanity

end HigherBord
