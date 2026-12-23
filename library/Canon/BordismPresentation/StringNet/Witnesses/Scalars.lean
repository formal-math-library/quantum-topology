/-
String nets coloured by scalars.
-/
import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.StringNet.PointedSkelBlock

/-!
# String nets coloured by scalars

For the category with one object and the field `k` as endomorphisms a coloured graph is a graph
with a scalar at every vertex. Its value in a piece of a disc is the product of the scalars there,
so the product of all the scalars vanishes on null combinations and is a linear functional on
every string-net space.

## Main definitions

* `BordismPresentation.StringNet.Scalars`: the category.
* `BordismPresentation.StringNet.Scalars.productMap`: the functional.
-/

universe w s

namespace BordismPresentation.StringNet

open CategoryTheory MonoidalCategory Set
open scoped Manifold ComplexConjugate

/-- The category with one object whose endomorphisms are the scalars. -/
abbrev Scalars (k : Type w) : Type :=
  TensorCat.PointedSkel k PUnit.{1}

namespace Scalars

open TensorCat

variable {k : Type w} [Field k]

/-- Its pivotal structure, with the scalar one. It is used as a local instance. -/
@[instance_reducible] noncomputable def pivotal : PivotalCategoryB (Scalars k) where
  pivotalIso X := PointedSkel.scalarIso (Subsingleton.elim (α := PUnit) _ _) 1
  pivotalIso_naturality f := PointedSkel.hom_ext (by simp)
  pivotalIso_tensor X Y := PointedSkel.hom_ext (by simp [doubleDualTensorHom])

attribute [local instance] pivotal

/-- The pivotal isomorphism has the scalar one. -/
@[simp] theorem pivotalIso_hom_val (X : Scalars k) :
    (PivotalCategoryB.pivotalIso X).hom.1 = 1 := rfl

/-- The inverse of the pivotal isomorphism has the scalar one. -/
@[simp] theorem pivotalIso_inv_val (X : Scalars k) :
    (PivotalCategoryB.pivotalIso X).inv.1 = 1 := by
  simp [PivotalCategoryB.pivotalIso]

/-- The inverse of the comparison of a concatenation has the scalar one. -/
@[simp] theorem appIso_inv_val {ι : Type*} (B : ι → Scalars k) (l l' : List ι) :
    (Autonomous.appIso B l l').inv.1 = 1 := by
  have h := congrArg Subtype.val (Autonomous.appIso B l l').hom_inv_id
  rwa [PointedSkel.comp_val, _root_.StringNet.appIso_hom_val, one_mul] at h

/-- Every coevaluation has the scalar one. -/
@[simp] theorem turnOn_val (a : Scalars k × Bool) : (turnOn a).1 = 1 := by
  rcases a with ⟨X, _ | _⟩ <;> simp [turnOn]

/-- Every evaluation has the scalar one. -/
@[simp] theorem turnOff_val (a : Scalars k × Bool) : (turnOff a).1 = 1 := by
  rcases a with ⟨X, _ | _⟩ <;> simp [turnOff]

/-- Inserting a morphism keeps its scalar. -/
@[simp] theorem insertLine_val (l r : List (Scalars k × Bool)) {m : List (Scalars k × Bool)}
    (f : 𝟙_ (Scalars k) ⟶ lineObj m) : (insertLine l r f).1 = f.1 := by
  simp [insertLine, _root_.StringNet.appIso_hom_val]

/-- Applying a morphism keeps its scalar. -/
@[simp] theorem removeLine_val (l r : List (Scalars k × Bool)) {m : List (Scalars k × Bool)}
    (f : lineObj m ⟶ 𝟙_ (Scalars k)) : (removeLine l r f).1 = f.1 := by
  simp [removeLine, _root_.StringNet.appIso_hom_val]

/-- Evaluations have the scalar one. -/
@[simp] theorem contractLines_val :
    ∀ X U W : List (Scalars k × Bool), (contractLines X U W).1 = 1
  | [], U, W => by simp [contractLines]
  | a :: X, U, W => by simp [contractLines, contractLines_val X]

/-- Rotation keeps the scalar. -/
@[simp] theorem rotateLine_val (a : Scalars k × Bool) (L : List (Scalars k × Bool))
    (f : 𝟙_ (Scalars k) ⟶ lineObj (a :: L)) : (rotateLine a L f).1 = f.1 := by
  simp [rotateLine]

/-- Composition along a cut multiplies the scalars. -/
@[simp] theorem glueLines_val (U X W : List (Scalars k × Bool))
    (f : 𝟙_ (Scalars k) ⟶ lineObj (U ++ X))
    (g : 𝟙_ (Scalars k) ⟶ lineObj (oppositeLine X ++ W)) :
    (glueLines U X W f g).1 = f.1 * g.1 := by
  simp [glueLines]

variable {S : Type s}

/-- The product of the scalars at the vertices of a graph that lie in a set. -/
noncomputable def product (G : GraphData (Scalars k) S) (K : Set S) : k :=
  ∏ᶠ v ∈ G.vertex ⁻¹' K, (G.vertexColour v).1

/-- The value of a graph in a piece of a disc is the product of the scalars in it, and the
vertices in the piece lie inside it. -/
theorem hasValue_val {G : GraphData (Scalars k) S} {h : ℂ → S} (hh : InjOn h unitSquare)
    {Q : Set ℂ} {L : List (Leg (Scalars k))}
    {c : 𝟙_ (Scalars k) ⟶ legsObj L} (hv : HasValue G h Q L c) :
    Q ⊆ unitSquare → c.1 = product G (h '' Q) ∧
      ∀ v, G.vertex v ∈ h '' Q → ∃ x ∈ interior Q, G.vertex v = h x := by
  classical
  induction hv with
  | @empty Q hd =>
    intro _
    have hno : ∀ v, G.vertex v ∉ h '' Q := fun v hv =>
      Set.disjoint_left.1 hd (Or.inl ⟨v, rfl⟩) hv
    refine ⟨?_, fun v hv => absurd hv (hno v)⟩
    rw [product, show G.vertex ⁻¹' (h '' Q) = ∅ from eq_empty_of_forall_notMem hno]
    simp
  | @vertex Q L v m he hs =>
    intro _
    have hm : G.vertex v ∈ h '' Q := ⟨m, interior_subset hs.1, hs.2.2.2.1.symm⟩
    refine ⟨?_, fun w hw => ⟨m, hs.1, by rw [hs.2.2.2.2.2.1 w hw, hs.2.2.2.1]⟩⟩
    have hf : G.vertex ⁻¹' (h '' Q) = {v} :=
      eq_singleton_iff_unique_mem.2 ⟨hm, fun w => hs.2.2.2.2.2.1 w⟩
    rw [product, hf, finprod_mem_singleton]
    simp
  | @strand Q e p m q φ χ _ _ _ _ _ _ _ _ _ _ _ _ hd =>
    intro _
    have hno : ∀ v, G.vertex v ∉ h '' Q := fun v hv =>
      Set.disjoint_left.1 hd ⟨v, rfl⟩ hv
    refine ⟨?_, fun v hv => absurd hv (hno v)⟩
    rw [product, show G.vertex ⁻¹' (h '' Q) = ∅ from eq_empty_of_forall_notMem hno]
    simp
  | rotate _ ih =>
    intro hQ
    obtain ⟨h1, h2⟩ := ih hQ
    exact ⟨by simpa using h1, h2⟩
  | @cut Q n b U X W L₁ L₂ c₁ c₂ _ _ hn _ _ _ _ _ _ ih₁ ih₂ =>
    intro hQ
    obtain ⟨e1, i1⟩ := ih₁ (inter_subset_left.trans hQ)
    obtain ⟨e2, i2⟩ := ih₂ (inter_subset_left.trans hQ)
    have hoff : ∀ x ∈ interior (Q ∩ {z : ℂ | (conj n * z).re ≤ b}), (conj n * x).re < b := by
      intro x hx
      have hx' : x ∈ interior {z : ℂ | (conj n * z).re ≤ b} :=
        interior_mono inter_subset_right hx
      have hx'' : x ∈ {z : ℂ | (conj n * z).re ≤ b} := interior_subset hx'
      refine lt_of_le_of_ne hx'' fun heq => ?_
      have hlim : Filter.Tendsto (fun t : ℝ => x + (t : ℂ) * n) (nhdsWithin 0 (Ioi 0))
          (nhds x) := by
        have hc : Continuous fun t : ℝ => x + (t : ℂ) * n := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (isOpen_interior.mem_nhds hx')).and
        self_mem_nhdsWithin).exists
      have h1 : x + (t : ℂ) * n ∈ {z : ℂ | (conj n * z).re ≤ b} := interior_subset ht
      simp only [mem_ofPred_eq] at h1
      have h2 : (conj n * (x + (t : ℂ) * n)).re = b + t * Complex.normSq n := by
        rw [← heq]
        simp [Complex.normSq_apply]
        ring
      have h3 : 0 < t * Complex.normSq n := mul_pos ht0 (Complex.normSq_pos.2 hn)
      linarith
    have hQ12 : h '' Q = h '' (Q ∩ {z : ℂ | (conj n * z).re ≤ b}) ∪
        h '' (Q ∩ {z : ℂ | b ≤ (conj n * z).re}) := by
      rw [← image_union, ← inter_union_distrib_left]
      refine congrArg _ (inter_eq_self_of_subset_left fun z _ => ?_).symm
      exact le_total (conj n * z).re b
    constructor
    · simp only [PointedSkel.comp_val, glueLines_val, PointedSkel.eqToHom_val, mul_one]
      rw [e1, e2, product, product, product, hQ12, preimage_union,
        finprod_mem_union ?_ (toFinite _) (toFinite _)]
      refine Set.disjoint_left.2 fun v h1 h2 => ?_
      obtain ⟨x, hx, ex⟩ := i1 v h1
      obtain ⟨y, hy, ey⟩ := h2
      obtain rfl := hh (hQ hy.1) (hQ (interior_subset hx).1) (ey.trans ex)
      exact absurd hy.2 (not_le.2 (hoff _ hx))
    · intro v hv
      rw [hQ12] at hv
      rcases hv with h' | h'
      · obtain ⟨x, hx, ex⟩ := i1 v h'
        exact ⟨x, interior_mono inter_subset_left hx, ex⟩
      · obtain ⟨x, hx, ex⟩ := i2 v h'
        exact ⟨x, interior_mono inter_subset_left hx, ex⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- Graphs that agree outside a set have the same product there. -/
theorem product_compl_eq {G G' : ColouredGraph (Scalars k) σ U} {K : Set S}
    (h : G.AgreeOutside G'.toGraphData K) :
    product G.toGraphData Kᶜ = product G'.toGraphData Kᶜ := by
  choose f hf he hc using h.1.2
  choose g hg he' hc' using h.2.2
  rw [product, product, finprod_mem_eq_finite_toFinset_prod _ (toFinite _),
    finprod_mem_eq_finite_toFinset_prod _ (toFinite _)]
  refine Finset.prod_bij' (fun v hv => f v ((toFinite _).mem_toFinset.1 hv))
    (fun v hv => g v ((toFinite _).mem_toFinset.1 hv)) (fun v hv => ?_) (fun v hv => ?_)
    (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · simpa [hf] using hv
  · simpa [hg] using hv
  · exact G.vertex_injective ((hg _ _).trans (hf _ _))
  · exact G'.vertex_injective ((hf _ _).trans (hg _ _))
  · simpa using congrArg Subtype.val (hc v ((toFinite _).mem_toFinset.1 hv)).1

variable (k σ U) in
/-- The functional on graphs: the product of all the scalars. -/
noncomputable def totalProduct : (ColouredGraph (Scalars k) σ U →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun G => product G.toGraphData univ

/-- The product of all the scalars kills the null combinations. -/
theorem nullSubspace_le_ker :
    nullSubspace k (Scalars k) σ U ≤ LinearMap.ker (totalProduct k σ U) := by
  classical
  refine Submodule.span_le.2 fun c hc => ?_
  obtain ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩ := hc
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
  have hsplit : ∀ i, product (G i).toGraphData univ =
      (y i).1 * product (G i).toGraphData (h '' unitSquare)ᶜ := fun i => by
    rw [(hasValue_val hd.injOn (hy i) subset_rfl).1, product, product,
      product, ← finprod_mem_union (disjoint_compl_right.preimage _) (toFinite _) (toFinite _),
      ← preimage_union, union_compl_self]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let i₀ : Fin n := ⟨0, hn⟩
  have hR : ∀ i, product (G i).toGraphData (h '' unitSquare)ᶜ =
      product (G i₀).toGraphData (h '' unitSquare)ᶜ := fun i => product_compl_eq (ha i i₀)
  have hsum : ∑ i, x i * (y i).1 = 0 := by
    let val : (𝟙_ (Scalars k) ⟶ legsObj L) →+ k :=
      { toFun := fun f => f.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have := congrArg val hv
    rw [map_sum, map_zero] at this
    exact this
  calc ∑ i, totalProduct k σ U (Finsupp.single (G i) (x i))
      = ∑ i, x i * (y i).1 * product (G i₀).toGraphData (h '' unitSquare)ᶜ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [totalProduct, Finsupp.linearCombination_single, hsplit, hR, smul_eq_mul, mul_assoc]
    _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

variable (k σ U) in
/-- The product of all the scalars as a functional on the string-net space. -/
noncomputable def productMap : NetSpace k (Scalars k) σ U →ₗ[k] k :=
  (nullSubspace k (Scalars k) σ U).liftQ (totalProduct k σ U) nullSubspace_le_ker

/-- The functional on the class of a graph. -/
theorem productMap_netClass (G : ColouredGraph (Scalars k) σ U) :
    productMap k σ U (netClass k σ (Finsupp.single G 1)) = product G.toGraphData univ := by
  simp [productMap, totalProduct, netClass]

/-- The functional is one on the class of the empty graph. -/
theorem productMap_netClass_empty :
    productMap k σ U (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1)) = 1 := by
  rw [productMap_netClass, product]
  exact finprod_mem_eq_one_of_forall_eq_one fun v _ => v.elim0

end Scalars

end BordismPresentation.StringNet
