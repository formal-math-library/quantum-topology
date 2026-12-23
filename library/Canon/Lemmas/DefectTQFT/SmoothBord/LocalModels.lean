/-
Stratified manifolds around the points of complexes modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.CylinderValid
import Canon.Lemmas.DefectTQFT.SmoothBord.ConePart
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.DefectTQFT.SmoothBord.ProductPart
import Canon.Lemmas.DefectTQFT.SmoothBord.RaisedPart
import Canon.Lemmas.DefectTQFT.SmoothBord.SmallParts
import Canon.Lemmas.FurtherTheory.PointDefects.StratumLinks
import Canon.Lemmas.OrientedStratified.MarkedCircle

/-!
# Local models of complexes

Let the defect data `D` triangulate the system `F` of adjacency maps for manifolds with smooth
strata.  Around each point near a modelled vertex a complex modelled on `D` is one of the
neighbourhoods that `F` allows.

## Main results

* `DefectTQFT.StratifiedComplex.isLocally_of_isModelledAt`
-/

open Set Filter Topology SignedModel OrientedStratified
open FurtherTheory.PointDefects

noncomputable section

universe u v

namespace DefectTQFT.StratifiedComplex

section Raise

variable {n c d : ℕ} {L : Fin (n + 2) → Type u}
  {P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {C : ∀ j, Set (Fin j → ℝ)}

theorem IsLocally.raise
    {N : Set (Stratification C d (Euc d) × (Euc d → Σ i : Fin (n + 1), L i.succ))}
    {p : P.Space} (h : P.IsLocally N p) :
    (raise P).IsLocally ((fun T => (T.1, Decorated.raise ∘ T.2)) '' N) (raiseSpace P p) :=
  fun U hU => by
    obtain ⟨T, hT, f, ⟨y, rfl⟩, hfU, hf⟩ := h _ ((raiseSpace P).continuous.continuousAt hU)
    exact ⟨_, mem_image_of_mem _ hT, raiseSpace P ∘ f, ⟨y, rfl⟩,
      by rintro - ⟨z, rfl⟩; exact hfU ⟨z, rfl⟩, hf.raise⟩

end Raise

/-- Around a point between the ends a product of a complex with the interval is the product with the
line of a neighbourhood in the complex. -/
theorem IsProduct.isLocally {n c d : ℕ} {L : Fin (n + 1) → Type u} {M : StratifiedComplex L (c + 1)}
    {W : StratifiedComplex L c} {i o : ℕ → ℕ} {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}
    (h : IsProduct M W i o g a b)
    {N : Set (Stratification fullSpace d (Euc d) × (Euc d → Σ i, L i))} {r : M.Space}
    (hr : M.IsLocally N r) {q : W.Space} {t : ℝ} (hq : evalAt W g q = (r.1, t)) (ht : t ∈ Ioo a b) :
    W.IsLocally ((fun T => (T.1.lineCylinder, fun y => T.2 (eucProdHomeomorph d y).1)) '' N) q :=
  fun U hU => by
  have hc : Continuous (evalAt W g) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  rw [(hc.isClosedEmbedding h.injective).isInducing.nhds_eq_comap, hq, nhds_prod_eq] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨V₁, h₁, V₂, h₂, hV⟩ := Filter.mem_prod_iff.1 hV
  obtain ⟨s, s', ⟨hs, hs'⟩, hsV⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Filter.inter_mem h₂ (isOpen_Ioo.mem_nhds ht))
  obtain ⟨T, hT, f, ⟨z, hz⟩, hfU, hf⟩ := hr _ (continuous_subtype_val.continuousAt h₁)
  obtain ⟨ha, hb⟩ := (Ioo_subset_Ioo_iff (hs.trans hs')).1 (hsV.trans inter_subset_right)
  obtain ⟨F, hF, hFV, hFt⟩ := h.exists_isOpenPart hf ha hb ⟨hs, hs'⟩ ⟨0, trivial⟩
  let k := eucProdHomeomorph d
  refine ⟨_, mem_image_of_mem _ hT, F ∘ k, ⟨k.symm (z, ⟨0, trivial⟩), h.injective ?_⟩, ?_,
    hF.comp k.injective (Stratification.isOrientedIsoAt_comap _ k k.isOpenEmbedding)⟩
  · rw [Function.comp_apply, k.apply_symm_apply, hFt, hz, hq]
  rintro - ⟨y, rfl⟩
  exact hVU (hV ⟨(hFV (k y)).1 ▸ hfU ⟨_, rfl⟩, (hsV (hFV (k y)).2).1⟩)

/-- The neighbourhoods that `F` allows, with the labels as a function. -/
def labelledModels {n : ℕ} {L : Fin (n + 1) → Type u} (F : (adjacencyLevel.{u} n).Maps L) :
    Set (Stratification fullSpace n (Euc n) × (Euc n → Σ i, L i)) :=
  (fun T => (T.toStratification, T.label)) '' (adjacencyLevel n).models F

/-- Complexes of shift one from those of one dimension less. -/
theorem isLocally_of_tail {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
    (ih : ∀ {P : StratifiedComplex (tail D).Label 0} {v : ℕ},
      IsModelledAt (tail D).adjacency P v → ∀ {p : P.Space}, p.1 = Pi.single v 1 →
        P.IsLocally (labelledModels F.1) p)
    {P : StratifiedComplex D.Label 1} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {p : P.Space}
    (hp : p.1 = Pi.single v 1) : P.IsLocally (closedModels F) p := by
  obtain ⟨P, rfl⟩ := exists_raise_eq P
  refine (ih (isModelledAt_tail_iff.2 hv) (p := (raiseSpace P).symm p) hp).raise.mono ?_
  rintro - ⟨-, ⟨T, hT, rfl⟩, rfl⟩
  exact ⟨T, hT, rfl⟩

/-- The space of dimension zero, a point with a sign. -/
def signedPoint (ε : ℤˣ) : Stratification fullSpace 0 (Euc 0) where
  skeleton _ := univ
  monotone _ _ _ := Subset.rfl
  skeleton_top := rfl
  orientation := signAtlas ε _
  strataAtlas
    | 0 => signAtlas ε _
    | j + 1 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 0 (Nat.succ_pos j)))
        fun _ h => absurd h id
  isModel := .inl rfl

theorem isTopOriented_signedPoint (ε : ℤˣ) : (signedPoint ε).IsTopOriented := fun e he x hx => by
  refine ⟨signChart ε 0, ?_, trivial, Eventually.of_forall fun y => ?_⟩
  · change _ ∈ (signAtlas ε (degreeGroupoid (fullSpace 0)) (X := Euc 0)).charts
    rw [signAtlas, dif_pos ⟨0⟩]
    exact MaximalAtlas.subset_generate _ _ (congrArg _ (Subsingleton.elim _ _))
  · obtain rfl := Subsingleton.elim x y
    exact Prod.ext (MarkedCircle.sign_of_mem_signAtlas ε he hx).symm (Subsingleton.elim _ _)

/-- A point of a complex of dimension zero. -/
theorem isOpenPart_zero {L : Fin 1 → Type u} {P : StratifiedComplex L 0} {v : ℕ} {p : P.Space}
    (hp : p.1 = Pi.single v 1) {T : Decorated fullSpace L (Euc 0)} (hT : T.IsTopOriented)
    (hx : P.label {v} = some (T.label 0)) (ho : ∀ {e : OpenPartialHomeomorph (T.stratum 0)
      (SignedModel (fullSpace 0))}, e ∈ (T.strataAtlas 0).charts → ∀ {z}, z ∈ e.source →
        (e z).1 = P.orient {v}) : P.IsOpenPart T.toStratification T.label fun _ => p := by
  have hps := support_eq_singleton hp
  have h1 : ∀ w : P.Space, 0 < w.1 v → w = p := fun w hw => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w.2.2.2.1
    have h2 := P.card_le hy
    have h3 := y.1.is_le
    have h4 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2
      ((ne_zero_iff_mem_support w v).1 hw.ne')) (by rw [Finset.card_singleton]; omega)
    exact Subtype.ext ((eq_single_of_support_subset_singleton w h4.ge).trans hp.symm)
  have h2 : IsOpen {p} := by
    convert isOpen_star (P := P) v
    ext w
    exact ⟨fun h => by rw [show w = p from h]; simp [hp], h1 w⟩
  have hT0 (z : Euc 0) : z ∈ T.stratum 0 := by
    have h3 := T.mem_stratum z
    rwa [show ((T.label z).1 : ℕ) = 0 by omega] at h3
  have hst {j : ℕ} {e : OpenPartialHomeomorph (T.stratum j) (SignedModel (fullSpace j))}
      (he : e ∈ (T.strataAtlas j).charts) : P.IsOriented (fun _ => p) e := by
    intro s hs _ z hz hzs _
    obtain rfl : {v} = s := hps.symm.trans hzs
    obtain rfl : j = 0 := by simpa using hs
    refine ⟨id, ?_, Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
    convert hasLocalDegree_id _ using 1
    rw [ho he hz, Int.units_mul_self]
  refine ⟨.of_continuous_injective_isOpenMap continuous_const (Function.injective_of_subsingleton _)
    fun s _ => ?_, fun z => ?_, fun z => ⟨0, ?_, hT0 z⟩,
    isOriented_of_isTopOriented rfl hT continuous_const (fun z _ => hT0 z) fun _ => hst, hst⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [image_empty]
      exact isOpen_empty
    · rwa [hs.image_const]
  · rw [labelAt, hps, hx, Subsingleton.elim z 0]
  · omega

/-- Points of a complex of dimension zero. -/
theorem isLocally_zero {D : DefectData.{u} 0} (F : (adjacencyLevel.{u} 0).Maps D.Label)
    {P : StratifiedComplex D.Label 0} {v : ℕ} {x : Σ i, D.Label i} (hx : P.label {v} = some x)
    {p : P.Space} (hp : p.1 = Pi.single v 1) : P.IsLocally (labelledModels F) p := by
  let T : Decorated fullSpace D.Label (Euc 0) :=
    { toStratification := signedPoint (P.orient {v})
      label _ := x
      mem_stratum _ := by
        rw [show (x.1 : ℕ) = 0 by omega]
        exact ⟨trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      isLocallyConstant _ := IsLocallyConstant.const _ }
  refine fun U hU => ⟨_, ⟨T, isTopOriented_signedPoint _, rfl⟩, fun _ => p, ⟨0, rfl⟩, ?_,
    isOpenPart_zero (T := T) hp (isTopOriented_signedPoint _) hx fun he _ hz =>
      MarkedCircle.sign_of_mem_signAtlas _ he hz⟩
  rintro - ⟨-, rfl⟩
  exact mem_of_mem_nhds hU

/-- The points in which a vertex has a large coordinate are close to it. -/
theorem exists_forall_lt_mem {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {v : ℕ} {p : P.Space} (hp : p.1 = Pi.single v 1) {U : Set P.Space} (hU : U ∈ 𝓝 p) :
    ∃ δ > 0, ∀ w : P.Space, 1 - δ < w.1 v → w ∈ U := by
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun w : P.Space => w.1 v := (continuous_apply v).comp continuous_subtype_val
  rcases Vᶜ.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun w _ => hVU (compl_empty_iff.1 h0 ▸ mem_univ w)⟩
  obtain ⟨z, hz, hmax⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn hne hc.continuousOn
  have hz1 : z.1 v < 1 := by
    refine (IsConeAt.apex_weight_le_one z).lt_of_ne fun h1 => hz ?_
    have hv : v ∈ P.vertexFinset := by_contra fun h => by simp [z.2.2.1 v h] at h1
    have h2 := Finset.add_sum_erase _ z.1 hv
    rw [z.2.2.2.2, h1, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ => z.2.1 i] at h2
    rwa [show z = p from Subtype.ext ((funext fun u => ?_).trans hp.symm)]
    rcases eq_or_ne u v with rfl | hu
    · rw [h1, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hu]
      exact by_cases (fun h => h2 u (Finset.mem_erase.2 ⟨hu, h⟩)) (z.2.2.1 u)
  refine ⟨1 - z.1 v, sub_pos.2 hz1, fun w hw => by_contra fun hwU => ?_⟩
  have := hmax (show w ∈ Vᶜ from fun h => hwU (hVU h))
  simp only [mem_ofPred_eq] at this
  linarith

/-- The link of a modelled vertex of index zero, with all orientations reversed, triangulates a
decorated sphere of the class that `F` prescribes. -/
theorem exists_link_triangulation {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {y : D.Label 0}
    (hy : P.label {v} = some ⟨0, y⟩) : ∃ (Q : StratifiedComplex (tail D).Label 0)
      (M : modelledSpheres ((adjacencyLevel n).models F.1)) (h : Q.Space ≃ₜ UnitSphere n),
      Equivalent (P.link v) (raise Q).reverse ∧ Quot.mk _ M = F.2.1 y (P.orient {v}) ∧
        Q.IsDecoratedTriangulation M.1 h := by
  obtain ⟨x, o, hx, -, hmod⟩ := hv
  obtain rfl := Option.some_inj.1 (hy.symm.trans hx)
  obtain ⟨h0, -⟩ | ⟨i, y', ε, S, hxy, hS, hoε, -, ho, e⟩ := hmod
  · exact absurd h0 (Fin.last_pos.ne)
  obtain rfl : i = 0 := Fin.castSucc_injective _ (congrArg Sigma.fst hxy).symm
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
  obtain rfl := ho rfl
  obtain rfl : ε = P.orient {v} := (one_mul ε).symm.trans (hoε rfl)
  obtain ⟨Q, M, h, hQ, hM, hh⟩ := hF.2 y (P.orient {v})
  refine ⟨Q, M, h, ?_, hM, hh⟩
  have hj := joinSphere_self (⟨(0 : Fin (n + 1)).castSucc, y⟩ : Σ i, D.Label i) 1 S
  rw [if_pos rfl] at hj
  obtain ⟨e₁⟩ := e
  obtain ⟨e₂, -⟩ := exists_iso_map S.reverse (f := (2 * · + 1)) fun p _ q _ h => by
    simp only at h; omega
  obtain ⟨e₃⟩ := class_mk_eq_mk_iff.1 (hS.trans hQ.symm)
  exact ⟨Iso.trans (hj ▸ e₁) (e₂.symm.trans e₃.reverse)⟩

/-- A vertex of index zero. -/
theorem isLocally_cone {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {y : D.Label 0}
    (hy : P.label {v} = some ⟨0, y⟩) {p : P.Space} (hp : p.1 = Pi.single v 1) :
    P.IsLocally (labelledModels F) p := by
  obtain ⟨Q, M, h, ⟨e⟩, hM, hh⟩ := exists_link_triangulation hF hv hy
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := exists_forall_lt_mem hp hU
  obtain ⟨f, hf, hf0, hfP⟩ := exists_isOpenPart_cone hy e hh M.2.2.2.1 M.2.2.1 hδ
  refine ⟨_, mem_image_of_mem _ (.inr ⟨y, P.orient {v}, M, hM, rfl⟩), f,
    ⟨0, Subtype.ext (hf0.trans hp.symm)⟩, ?_, hfP⟩
  rintro - ⟨z, rfl⟩
  exact hδU _ (hf z)

/-- In the sphere around a point of a stratum of positive dimension there are vertices of the
stratum, of either sign if it is a line. -/
theorem exists_vertex_joinSphere {n : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i}
    (hx : 0 < (x.1 : ℕ)) (o ε : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    ∃ a, (joinSphere 1 x o S).label {a} = some x ∧
      ((joinSphere 1 x o S).IsTop {a} → (joinSphere 1 x o S).orient {a} = ε) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have h1 : (joinSphere 1 x o S).label {2 * (k + 1)} = some x := label_joinSphere_last (by omega)
  rcases eq_or_ne k 0 with rfl | h
  · have key (a : ℕ) (ht : (joinSphere 1 x o S).IsTop {2 * a}) :
        (joinSphere 1 x o S).orient {2 * a} = o * (-1) ^ (Finset.range 2 \ {a}).sum id := by
      have h0 : oddPart {2 * a} = ∅ := by simp [oddPart, Finset.filter_singleton]
      have h1 : evenPart {2 * a} = {a} := by simp [evenPart, Finset.filter_singleton]
      refine (if_pos ht).trans ?_
      rw [if_pos h0, h0, h1, mul_one, hk]
      simp [shuffleSign]
    rcases eq_or_ne ε o with rfl | ho
    · exact ⟨2, h1, fun ht => (key 1 ht).trans (mul_one ε)⟩
    · refine ⟨0, ?_, fun ht => (key 0 ht).trans ?_⟩
      · have h0 : evenPart {0} ⊂ Finset.range 2 := by decide
        refine (if_neg ?_).trans (if_pos rfl)
        rw [hk]
        simpa using h0
      · rw [Int.units_ne_iff_eq_neg.1 ho]
        exact mul_neg_one o
  · refine ⟨_, h1, fun ⟨y, hy, hc⟩ => ?_⟩
    obtain rfl := Option.some_inj.1 (h1.symm.trans hy)
    simp at hc
    omega

/-- Around a vertex of positive index a modelled complex is a product with an interval: there is a
product of a complex, modelled at a vertex `a`, in which the point of height one over `a` is a
vertex that has the same link and label.  The sign of `a` may be chosen if it is a point
stratum. -/
theorem exists_isProduct {n : ℕ} {D : DefectData.{u} (n + 1)} {P : StratifiedComplex D.Label 0}
    {v : ℕ} (hv : IsModelledAt D.adjacency P v) {y : Σ i, (tail D).Label i}
    (hy : P.label {v} = some (Decorated.raise y)) (ε : ℤˣ) :
    ∃ (J : StratifiedComplex (tail D).Label 0) (a : ℕ) (r : J.Space)
      (W : StratifiedComplex D.Label 0) (i o : ℕ → ℕ) (g : ℕ → (ℕ → ℝ) × ℝ) (w : ℕ) (q : W.Space),
      IsModelledAt (tail D).adjacency J a ∧ J.label {a} = some y ∧
      (J.IsTop {a} → J.orient {a} = ε) ∧ r.1 = Pi.single a 1 ∧ IsProduct (raise J) W i o g 0 2 ∧
      W.label {w} = some (Decorated.raise y) ∧ Equivalent (W.link w) (P.link v) ∧
      q.1 = Pi.single w 1 ∧ evalAt W g q = (r.1, 1) := by
  obtain ⟨x, hxy⟩ : ∃ x, x = Decorated.raise y := ⟨_, rfl⟩
  have h0 : 0 < (x.1 : ℕ) := hxy ▸ Nat.succ_pos _
  rw [← hxy] at hy ⊢
  obtain ⟨S, o, e⟩ : ∃ S o, Equivalent (P.link v) (joinSphere 1 x o S) := by
    obtain ⟨x', o, hx', -, ⟨-, -, h⟩ | ⟨i, y, ε, S, rfl, -, -, -, -, h⟩⟩ := id hv <;>
      obtain rfl := Option.some_inj.1 (hy.symm.trans hx') <;> exact ⟨_, _, h⟩
  obtain ⟨a, ha, hao⟩ := exists_vertex_joinSphere h0 o ε S
  have hJ := (hasInvariantModels D 1).of_equivalent (equivalence_equivalent.symm e)
      fun a ha => isModelledAt_link hv ha
  generalize joinSphere 1 x o S = J at *
  obtain ⟨J, rfl⟩ := exists_raise_eq J
  have haV : a ∈ (raise J).vertices := mem_faces.2 (ha ▸ rfl)
  have haJ : J.label {a} = some y := by
    obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 ha
    exact hz.trans (congrArg some (raiseLabel_injective (hzx.trans hxy)))
  let W := Prebordism.prism (raise J)
  have hW : IsModelledAt D.adjacency W (3 * a + 1) :=
    Prebordism.isModelledAt_cylinder ⟨raise J, hJ⟩ haV
  have hWx : W.label {3 * a + 1} = some x := by
    change Prebordism.prismLabel (raise J) {3 * a + 1} = _
    rw [Prebordism.prismLabel, if_pos ⟨by simp, by simp⟩, Finset.image_singleton,
      show (3 * a + 1) / 3 = a by omega, ha]
  refine ⟨J, a, ⟨_, single_mem_points (mem_faces.2 (haJ ▸ rfl))⟩, W, _, _, _, 3 * a + 1,
    ⟨Pi.single (3 * a + 1) 1, single_mem_points (mem_faces.2 (hWx ▸ rfl))⟩,
    isModelledAt_tail_iff.2 (hJ a haV), haJ, fun ht => hao (isTop_raise.2 ht), rfl,
    isProduct_prism zero_lt_two, hWx, FurtherTheory.equivalent_link hW hv hWx hy h0, rfl, ?_⟩
  rw [evalAt, Finset.sum_eq_single_of_mem (3 * a + 1)
    (mem_vertexFinset.2 (mem_faces.2 (hWx ▸ rfl))) fun b _ hb => by simp [hb]]
  have h1 : (3 * a + 1) / 3 = a := by omega
  have h2 : (3 * a + 1) % 3 = 1 := by omega
  simp [prismPlace, h1, h2]

/-- A vertex of positive index. -/
theorem isLocally_product {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
    (ih : ∀ {P : StratifiedComplex (tail D).Label 0} {v : ℕ},
      IsModelledAt (tail D).adjacency P v → ∀ {p : P.Space}, p.1 = Pi.single v 1 →
        P.IsLocally (labelledModels F.1) p)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v)
    {y : Σ i, (tail D).Label i} (hy : P.label {v} = some (Decorated.raise y)) {p : P.Space}
    (hp : p.1 = Pi.single v 1) : P.IsLocally (labelledModels F) p := by
  obtain ⟨J, a, r, W, i, o, g, w, q, ha, -, -, hr, hW, hw, e, hq, hqr⟩ := exists_isProduct hv hy 1
  refine ((hW.isLocally (ih ha hr).raise hqr (by norm_num)).mono ?_).of_link (Nat.add_zero _)
    (Nat.succ_pos _) hw hy e hq hp
  rintro - ⟨-, ⟨-, ⟨T, hT, rfl⟩, rfl⟩, rfl⟩
  exact ⟨T.lineCylinder, .inl ⟨T, hT, rfl⟩, rfl⟩

/-- A vertex modelled on `D` has neighbourhoods that `F` allows. -/
theorem isLocally_vertex : ∀ {n : ℕ} {D : DefectData.{u} n}
    {F : (adjacencyLevel.{u} n).Maps D.Label} (_ : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (_ : IsModelledAt D.adjacency P v) {p : P.Space}
    (_ : p.1 = Pi.single v 1), P.IsLocally (labelledModels F) p
  | 0, _, F, _, _, _, ⟨_, _, hx, _⟩, _, hp => isLocally_zero F hx hp
  | _ + 1, _, _, hF, _, _, hv, _, hp => by
    obtain ⟨⟨i, y⟩, -, hx, -⟩ := id hv
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact isLocally_cone hF hv hx hp
    · exact isLocally_product (isLocally_vertex hF.1) hv (y := ⟨i, y⟩) hx hp

/-- What holds at modelled vertices holds at all points near them, which are vertices of other
triangulations. -/
theorem IsLocally.of_vertex {n c d : ℕ} (hd : d + c = n) {D : DefectData.{u} n}
    {N : Set (Stratification fullSpace d (Euc d) × (Euc d → Σ i, D.Label i))}
    (h : ∀ {R : StratifiedComplex D.Label c} {m : ℕ}, IsModelledAt D.adjacency R m →
      ∀ {x : R.Space}, x.1 = Pi.single m 1 → R.IsLocally N x)
    {P : StratifiedComplex D.Label c} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {p : P.Space}
    (hp : 0 < p.1 v) : P.IsLocally N p := by
  obtain ⟨R, E, m, x, -, hx, rfl⟩ := exists_vertex_at p
  exact (h (isModelledAt_of_iso E hv x hx hp) hx).iso hd E

/-- Around the points near a modelled vertex a complex is one of the neighbourhoods that `F`
allows. -/
theorem isLocally_of_isModelledAt {n : ℕ} {D : DefectData.{u} n}
    {F : (adjacencyLevel.{u} n).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {p : P.Space}
    (hp : 0 < p.1 v) : P.IsLocally (labelledModels F) p :=
  .of_vertex rfl (isLocally_vertex hF) hv hp

/-- The same for the closed manifolds of one dimension less. -/
theorem isLocally_closedModels {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 1} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {p : P.Space}
    (hp : 0 < p.1 v) : P.IsLocally (closedModels F) p :=
  .of_vertex rfl (isLocally_of_tail (isLocally_vertex hF.1)) hv hp

end DefectTQFT.StratifiedComplex
