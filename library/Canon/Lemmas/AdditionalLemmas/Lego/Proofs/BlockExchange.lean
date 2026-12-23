/-
The exchange of neighbouring blocks of holes by the half twist at a node.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Braiding
import Canon.Lemmas.AdditionalLemmas.Lego.LowerClasses
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Parametrisations

/-!
# Exchanging blocks of holes

Two neighbouring blocks of holes are exchanged by the half twist of the standard pair of pants, read
from the node of the two blocks to that of the exchanged ones.  Such an exchange carries the arcs
below the holes of the left block to those of the right one, and the arcs below the holes of the
right block to those of the left one followed by a turn around the other block.  As homeomorphisms
of the disc with holes are known up to isotopy by what they do to these arcs, this gives the two
hexagons.

## Main definition

* `AdditionalLemmas.Lego.blockExchange`: the exchange of two neighbouring blocks.

## Main results

* `AdditionalLemmas.Lego.modelIsotopic_blockExchange_left`,
  `AdditionalLemmas.Lego.modelIsotopic_blockExchange_right`: the two hexagons for blocks of any size.
* `AdditionalLemmas.Lego.modelIsotopic_blockExchange_two_one`,
  `AdditionalLemmas.Lego.modelIsotopic_blockExchange_one_two`: the hexagons of three holes, with the half
  twists `adjacentTwist`.
-/

open scoped ComplexConjugate
open Metric Set BordismPresentation.GenusZero
open Surface hiding holeCentre
open Path.Homotopic.Quotient (mk)
open StableMappingClass (mapClass)
open AdditionalLemmas.Lego.PantsPaths (closedPants left right outer leftOuter rightOuter rightLoop
  halfTwistMap)

noncomputable section

namespace AdditionalLemmas.Lego

variable {k s p q : ℕ} {z : ℂ}

/-- The half twist of the standard pair of pants read at a node: it exchanges the blocks
`s, …, s + p - 1` and `s + p, …, s + p + q - 1` of holes. -/
def blockExchange (k s p q : ℕ) : ℂ ≃ₜ ℂ :=
  ((nodeMap k s p q).symm.trans Planar.halfTwistHomeo).trans (nodeMap k s q p)

theorem blockExchange_one (k s : ℕ) : blockExchange k s 1 1 = nodeTwist k s :=
  rfl

/-- In the coordinates of the nodes it is the half twist. -/
theorem blockExchange_nodeMap (k s p q : ℕ) (z : ℂ) :
    blockExchange k s p q (nodeMap k s p q z) = nodeMap k s q p (Planar.halfTwist z) := by
  simp [blockExchange, Planar.coe_halfTwistHomeo]

/-- Outside the disc of the node nothing moves. -/
theorem blockExchange_of_le (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hz : nodeRadius (p + q) ≤ ‖z - nodeCentre k s (p + q)‖) : blockExchange k s p q z = z := by
  obtain ⟨w, rfl⟩ := (nodeMap k s p q).surjective z
  have hw := (norm_nodeMap_sub_outer hp hq w).1.1 hz
  rw [blockExchange_nodeMap, Planar.halfTwist_outer hw, nodeMap_of_outer hp hq hw,
    nodeMap_of_outer hq hp hw, add_comm q p]

/-- The disc of the left block is translated. -/
theorem blockExchange_left (hp : 1 ≤ p) (hq : 1 ≤ q) (hz : ‖z - nodeCentre k s p‖ ≤ nodeRadius p) :
    blockExchange k s p q z = z + (2 * q : ℝ) := by
  obtain ⟨w, rfl⟩ := (nodeMap k s p q).surjective z
  have hw := (norm_nodeMap_sub_left hp hq w).1.1 hz
  rw [blockExchange_nodeMap, Planar.halfTwist_left hw, nodeMap_of_left hp hq hw,
    nodeMap_of_right hq hp (by rwa [show w + 2 - 1 = w + 1 by ring])]
  simp only [nodeCentre]
  push_cast
  ring

/-- The disc of the right block is translated. -/
theorem blockExchange_right (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hz : ‖z - nodeCentre k (s + p) q‖ ≤ nodeRadius q) :
    blockExchange k s p q z = z + (-(2 * p) : ℝ) := by
  obtain ⟨w, rfl⟩ := (nodeMap k s p q).surjective z
  have hw := (norm_nodeMap_sub_right hp hq w).1.1 hz
  rw [blockExchange_nodeMap, Planar.halfTwist_right hw, nodeMap_of_right hp hq hw,
    nodeMap_of_left hq hp (by rwa [show w - 2 + 1 = w - 1 by ring])]
  simp only [nodeCentre]
  push_cast
  ring

/-- The discs of other blocks stay. -/
theorem blockExchange_outside {i m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h : s + (p + q) ≤ i ∨ i + m ≤ s) (hz : ‖z - nodeCentre k i m‖ ≤ nodeRadius m) :
    blockExchange k s p q z = z :=
  blockExchange_of_le hp hq (not_lt.1 fun h' => disjoint_left.1
    (disjoint_closedBall_node_or (k := k) (by omega) hm h) (mem_closedBall_iff_norm.2 h'.le)
    (mem_closedBall_iff_norm.2 hz))

/-- **The exchange of two blocks is a homeomorphism of the model.** -/
theorem isModelHomeo_blockExchange (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : s + p + q ≤ k) :
    IsModelHomeo k (blockExchange k s p q) := by
  have h1 (j : Fin k) : ∃ j' : Fin k, ∀ z, ‖z - holeCentre k j‖ ≤ 1 / 2 →
      blockExchange k s p q z = z + (holeCentre k j' - holeCentre k j) := by
    have hj {s' m' : ℕ} (hs : s' ≤ j) (hm : j + 1 ≤ s' + m') {z : ℂ}
        (hz : ‖z - holeCentre k j‖ ≤ 1 / 2) : ‖z - nodeCentre k s' m'‖ ≤ nodeRadius m' := by
      rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hz
      exact mem_closedBall_iff_norm.1 (closedBall_node_subset le_rfl hs hm
        (mem_closedBall_iff_norm.2 hz))
    by_cases hl : s ≤ j ∧ j + 1 ≤ s + p
    · refine ⟨⟨j + q, by omega⟩, fun z hz => ?_⟩
      rw [blockExchange_left hp hq (hj hl.1 hl.2 hz)]
      simp only [holeCentre]
      push_cast
      ring
    by_cases hr : s + p ≤ j ∧ j + 1 ≤ s + p + q
    · refine ⟨⟨j - p, by omega⟩, fun z hz => ?_⟩
      rw [blockExchange_right hp hq (hj hr.1 hr.2 hz)]
      simp only [holeCentre]
      push_cast [Nat.cast_sub (show p ≤ j by omega)]
      ring
    refine ⟨j, fun z hz => ?_⟩
    rw [sub_self, add_zero]
    rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hz
    exact blockExchange_outside hp hq le_rfl (by omega) hz
  choose π hπ using h1
  have hc (j : Fin k) : blockExchange k s p q (holeCentre k j) = holeCentre k (π j) := by
    rw [hπ j _ (by simp), add_sub_cancel]
  have hinj : Function.Injective π := fun i j h => by
    have h2 := (blockExchange k s p q).injective ((hc i).trans (h ▸ (hc j).symm))
    by_contra hij
    have h3 := two_le_norm_holeCentre_sub (k := k) (fun h => hij (Fin.ext h))
    rw [h2, sub_self, norm_zero] at h3
    norm_num at h3
  refine ⟨fun z hz => blockExchange_of_le hp hq (not_lt.1 fun h => ?_),
    .ofBijective π (Finite.injective_iff_bijective.1 hinj), hπ⟩
  have h2 := ball_node_subset (k := k) (s := 0) (m := k) (by omega) (Nat.zero_le s)
    (by omega : s + (p + q) ≤ 0 + k) (mem_ball_iff_norm.2 h)
  rw [nodeCentre_self, mem_ball_zero_iff] at h2
  linarith

/-! ### The action on classes of paths -/

variable {g g' : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the model as a map of the disc with holes. -/
def discMap (hg : IsModelHomeo k g) : C(modelDisc k, modelDisc k) :=
  ⟨fun z => ⟨g z, (hg.mem_modelDisc_iff z).2 z.2⟩, by fun_prop⟩

theorem discMap_outer (hk : 2 ≤ k) (hg : IsModelHomeo k g) :
    discMap hg (lowerIncl k (outerPt hk)) = lowerIncl k (outerPt hk) :=
  Subtype.ext (hg.fixed _ (by
    have h := norm_lowPoint_sub (k := k) (s := 0) (m := k) (by omega)
    rw [nodeCentre_self, sub_zero] at h
    exact h.ge))

/-- **Homeomorphisms of the model with the same action on the arcs below the holes** are
isotopic. -/
theorem modelIsotopic_of_mapClass (hk : 2 ≤ k) (hg : IsModelHomeo k g) (hg' : IsModelHomeo k g')
    (h : ∀ (j : ℕ) (hj : j + 1 ≤ k), ∃ (a : modelDisc k)
      (hx : discMap hg (lowerIncl k (lowPt le_rfl hj)) = a)
      (hx' : discMap hg' (lowerIncl k (lowPt le_rfl hj)) = a),
      mapClass (discMap hg) hx (discMap_outer hk hg) (lowerClass hk _ _) =
        mapClass (discMap hg') hx' (discMap_outer hk hg') (lowerClass hk _ _)) :
    ModelIsotopic k g g' := by
  have h1 : ModelIsotopic k (g'⁻¹ * g) 1 := by
    refine modelIsotopic_one_of_keepsLower hk (hg'.inv.mul hg) fun j => ?_
    obtain ⟨a, hx, hx', h⟩ := h j j.2
    have := contractibleSpace_lowerHalf hk
    set P : lowerHalf k := lowPt le_rfl j.2
    set O := outerPt hk
    let F := discMap hg'.inv
    let K := discMap (hg'.inv.mul hg)
    have hO : K (lowerIncl k O) = lowerIncl k O := discMap_outer hk _
    have hFO : F (lowerIncl k O) = lowerIncl k O := discMap_outer hk _
    have hFP : F a = lowerIncl k P := by
      rw [← hx']
      exact Subtype.ext (g'.symm_apply_apply _)
    have hP : K (lowerIncl k P) = lowerIncl k P := (congrArg F hx).trans hFP
    have h2 : mapClass K hP hO (lowerClass hk P O) = lowerClass hk P O := by
      have h3 := congrArg (mapClass F hFP hFO) h
      have h4 (z) : (F.comp (discMap hg')) z = z := Subtype.ext (g'.symm_apply_apply _)
      rw [StableMappingClass.mapClass_mapClass _ _ _ _ _ _ hP hO,
        StableMappingClass.mapClass_mapClass _ _ _ _ _ _ (h4 _) (h4 _),
        StableMappingClass.mapClass_of_forall_eq _ h4] at h3
      exact h3
    let γ := PathConnectedSpace.somePath O P
    let δ := γ.map (lowerIncl k).continuous
    have hδ : mk δ = (lowerClass hk P O).symm :=
      (mk_eq_lowerClass hk fun t => (γ t).2.2).trans (lowerClass_symm P O).symm
    refine ⟨⟨fun t => γ t, by fun_prop⟩, lowerIncl k O, lowerIncl k P,
      (δ.map K.continuous).cast hO.symm hP.symm, δ, ?_, ?_, fun t => (γ t).2, fun t => rfl,
      fun t => (γ t).2.2, Path.Homotopic.Quotient.eq.1 ?_⟩
    · refine (congrArg Subtype.val γ.source).trans ?_
      show lowPoint k 0 k = _
      rw [lowPoint, nodeCentre_self, zero_sub, neg_mul]
    · refine (congrArg Subtype.val γ.target).trans ?_
      show lowPoint k j 1 = _
      rw [lowPoint, nodeRadius_one, holeCentre_eq_nodeCentre]
      norm_num
    · change mapClass K hO hP (mk δ) = mk δ
      rw [hδ, StableMappingClass.mapClass_symm, h2]
  simpa [ModelIsotopic] using h1

/-- The action of a product. -/
theorem mapClass_mul (hg : IsModelHomeo k g) (hg' : IsModelHomeo k g')
    {x y x' y' x'' y'' : modelDisc k} (hx : discMap hg' x = x') (hy : discMap hg' y = y')
    (hx' : discMap hg x' = x'') (hy' : discMap hg y' = y'') (P : Path.Homotopic.Quotient x y) :
    mapClass (discMap (hg.mul hg')) ((congrArg (discMap hg) hx).trans hx')
      ((congrArg (discMap hg) hy).trans hy') P =
        mapClass (discMap hg) hx' hy' (mapClass (discMap hg') hx hy P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
  subst hx hy hx' hy'
  rfl

/-- A homeomorphism which translates the circle of a block and keeps the arcs below the holes
translates turns. -/
theorem mapClass_blockTurn {i j m : ℕ} (hk : 2 ≤ k) (hg : IsModelHomeo k g) (hm : 1 ≤ m)
    (hik : i + m ≤ k) (hjk : j + m ≤ k)
    (hx : discMap hg (lowerIncl k (lowPt hm hik)) = lowerIncl k (lowPt hm hjk))
    (h : ∀ z ∈ sphere (nodeCentre k i m) (nodeRadius m),
      g z = z + (nodeCentre k j m - nodeCentre k i m))
    (h' : mapClass (discMap hg) hx (discMap_outer hk hg) (lowerClass hk _ _) = lowerClass hk _ _) :
    mapClass (discMap hg) (discMap_outer hk hg) (discMap_outer hk hg) (blockTurn hk hm hik) =
      blockTurn hk hm hjk := by
  have h1 : mapClass (discMap hg) hx hx (mk (blockLoop hm hik)) = mk (blockLoop hm hjk) :=
    congrArg mk (Path.ext (funext fun t => Subtype.ext ((h _ (mem_sphere_block k i hm t)).trans
      (by rw [sub_add_sub_cancel', blockLoop]; rfl))))
  rw [blockTurn, StableMappingClass.mapClass_trans _ _ hx, StableMappingClass.mapClass_trans _ _ hx,
    StableMappingClass.mapClass_symm, h1, h', ← lowerClass_symm, StableMappingClass.mapClass_symm,
    h', lowerClass_symm]
  rfl

/-- The half twist carries the seam of the right hole to that of the left one, followed by a turn
around the right hole. -/
theorem mapClass_halfTwist_rightOuter_eq :
    mapClass halfTwistMap PantsPaths.halfTwistMap_right PantsPaths.halfTwistMap_outer
      (mk rightOuter) = (mk leftOuter).trans ((mk rightOuter).symm.trans
        ((mk rightLoop).symm.trans (mk rightOuter))) := by
  rw [PantsPaths.mapClass_halfTwist_rightOuter, PantsPaths.mk_outerLoop]
  simp only [Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm_trans]

section Action

variable (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + p + q ≤ k)

/-- In the coordinates of the nodes the exchange of the blocks acts as the half twist. -/
theorem mapClass_nodeIncl (hs' : s + (p + q) ≤ k) (hs'' : s + (q + p) ≤ k) {x y x' y' : closedPants}
    {a b a' b' : modelDisc k} (P : Path.Homotopic.Quotient x y)
    (hx : nodeIncl hp hq hs' x = a) (hy : nodeIncl hp hq hs' y = b)
    (ha : discMap (isModelHomeo_blockExchange hp hq hs) a = a')
    (hb : discMap (isModelHomeo_blockExchange hp hq hs) b = b') (hxx : halfTwistMap x = x')
    (hyy : halfTwistMap y = y') (hx' : nodeIncl hq hp hs'' x' = a')
    (hy' : nodeIncl hq hp hs'' y' = b') :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) ha hb
      (mapClass (nodeIncl hp hq hs') hx hy P) =
        mapClass (nodeIncl hq hp hs'') hx' hy' (mapClass halfTwistMap hxx hyy P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
  subst hx hy hxx hyy ha hb
  exact congrArg mk (Path.ext (funext fun t => Subtype.ext (blockExchange_nodeMap k s p q (γ t))))

/-- The seam of the left block goes to that of the right one. -/
theorem mapClass_blockExchange_left {a b a' : lowerHalf k} (ha : (a : ℂ) = lowPoint k s p)
    (hb : (b : ℂ) = lowPoint k s (p + q)) (ha' : (a' : ℂ) = lowPoint k (s + q) p)
    (hx : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k a) = lowerIncl k a')
    (hy : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k b) = lowerIncl k b) :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) hx hy (lowerClass hk a b) =
      lowerClass hk a' b := by
  have hs' : s + (p + q) ≤ k := by omega
  have hs'' : s + (q + p) ≤ k := by omega
  rw [← mapClass_nodeIncl_leftOuter hk hp hq hs'
      (Subtype.ext ((nodeMap_leftPoint hp hq).trans ha.symm))
      (Subtype.ext ((nodeMap_outerPoint hp hq).trans hb.symm)),
    mapClass_nodeIncl hp hq hs hs' hs'' (mk leftOuter) _ _ hx hy PantsPaths.halfTwistMap_left
      PantsPaths.halfTwistMap_outer (Subtype.ext ((nodeMap_rightPoint hq hp).trans ha'.symm))
      (Subtype.ext ((nodeMap_outerPoint hq hp).trans (by rw [add_comm]; exact hb.symm))),
    PantsPaths.mapClass_halfTwist_leftOuter, mapClass_nodeIncl_rightOuter hk]

/-- The seam of the right block goes to that of the left one, followed by a turn around the other
block. -/
theorem mapClass_blockExchange_right {a b a' : lowerHalf k} (ha : (a : ℂ) = lowPoint k (s + p) q)
    (hb : (b : ℂ) = lowPoint k s (p + q)) (ha' : (a' : ℂ) = lowPoint k s q)
    (hx : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k a) = lowerIncl k a')
    (hy : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k b) = lowerIncl k b)
    (hc : s + q + p ≤ k) :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) hx hy (lowerClass hk a b) =
      (lowerClass hk a' (lowPt hp hc)).trans
        ((mk (blockLoop hp hc)).symm.trans (lowerClass hk (lowPt hp hc) b)) := by
  have hs' : s + (p + q) ≤ k := by omega
  have hs'' : s + (q + p) ≤ k := by omega
  have hl : nodeIncl hq hp hs'' left = lowerIncl k a' :=
    Subtype.ext ((nodeMap_leftPoint hq hp).trans ha'.symm)
  have hr := nodeIncl_right hq hp hs''
  have ho : nodeIncl hq hp hs'' outer = lowerIncl k b :=
    Subtype.ext ((nodeMap_outerPoint hq hp).trans (by rw [add_comm]; exact hb.symm))
  rw [← mapClass_nodeIncl_rightOuter hk hp hq hs'
      (Subtype.ext ((nodeMap_rightPoint hp hq).trans ha.symm))
      (Subtype.ext ((nodeMap_outerPoint hp hq).trans hb.symm)),
    mapClass_nodeIncl hp hq hs hs' hs'' (mk rightOuter) _ _ hx hy PantsPaths.halfTwistMap_right
      PantsPaths.halfTwistMap_outer hl ho,
    mapClass_halfTwist_rightOuter_eq, StableMappingClass.mapClass_trans _ hl ho ho,
    StableMappingClass.mapClass_trans _ ho hr ho, StableMappingClass.mapClass_trans _ hr hr ho,
    StableMappingClass.mapClass_symm, StableMappingClass.mapClass_symm,
    mapClass_nodeIncl_leftOuter hk, mapClass_nodeIncl_rightOuter hk, mapClass_nodeIncl_rightLoop,
    lowerClass_symm, lowerClass_trans_trans]

variable {i j m : ℕ}

/-- The exchange of the blocks moves the lowest point of a block inside the left one. -/
theorem discMap_left (hm : 1 ≤ m) (hi : s ≤ i) (hi' : i + m ≤ s + p) (hj : j = i + q)
    (hik : i + m ≤ k) (hjk : j + m ≤ k) :
    discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k (lowPt hm hik)) =
      lowerIncl k (lowPt hm hjk) := by
  subst hj
  refine Subtype.ext ((blockExchange_left hp hq (mem_closedBall_iff_norm.1
    (lowPoint_mem_lowerBlock hm hi hi').1)).trans ?_)
  show lowPoint k i m + _ = lowPoint k (i + q) m
  simp only [lowPoint, nodeCentre]
  push_cast
  ring

/-- The exchange of the blocks moves the lowest point of a block inside the right one. -/
theorem discMap_right (hm : 1 ≤ m) (hi : s + p ≤ i) (hi' : i + m ≤ s + p + q) (hj : i = j + p)
    (hik : i + m ≤ k) (hjk : j + m ≤ k) :
    discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k (lowPt hm hik)) =
      lowerIncl k (lowPt hm hjk) := by
  subst hj
  refine Subtype.ext ((blockExchange_right hp hq (mem_closedBall_iff_norm.1
    (lowPoint_mem_lowerBlock hm hi hi').1)).trans ?_)
  show lowPoint k (j + p) m + _ = lowPoint k j m
  simp only [lowPoint, nodeCentre]
  push_cast
  ring

/-- Points outside the disc of the two blocks stay. -/
theorem discMap_outside {a : lowerHalf k} (ha : (a : ℂ) ∈ lowerOutside k s (p + q)) :
    discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k a) = lowerIncl k a :=
  Subtype.ext (blockExchange_of_le hp hq ha.2)

/-- Arcs outside the disc of the two blocks keep their class. -/
theorem mapClass_arc_outside {a : lowerHalf k} (ha : (a : ℂ) ∈ lowerOutside k s (p + q))
    (hx : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k a) = lowerIncl k a) :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) hx (discMap_outer hk _)
      (lowerClass hk a (outerPt hk)) = lowerClass hk a (outerPt hk) :=
  mapClass_lowerClass (joinedIn_lowerOutside hk (by omega) (by omega) ha) (fun z hz => hz.1)
    (fun z hz => (congrArg Complex.im (blockExchange_of_le hp hq hz.2)).trans_le hz.1.2) _ _

/-- Arcs from the left block go to those from the right one. -/
theorem mapClass_arc_left (hm : 1 ≤ m) (hi : s ≤ i) (hi' : i + m ≤ s + p) (hj : j = i + q)
    (hik : i + m ≤ k) (hjk : j + m ≤ k)
    (hx : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k (lowPt hm hik)) =
      lowerIncl k (lowPt hm hjk)) :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) hx (discMap_outer hk _)
      (lowerClass hk _ _) = lowerClass hk _ _ := by
  have hN := lowPoint_mem_lowerOutside (k := k) (s := s) (m := p + q) (by omega) (by omega)
  let N : lowerHalf k := ⟨lowPoint k s (p + q), hN.1⟩
  have h1 := discMap_left hp hq hs hp le_rfl le_rfl rfl (by omega) (by omega)
  have h2 := discMap_outside hp hq hs (a := N) hN
  rw [← lowerClass_trans _ (lowPt hp (by omega : s + p ≤ k)), ← lowerClass_trans (lowPt hp _) N,
    StableMappingClass.mapClass_trans _ hx h1, StableMappingClass.mapClass_trans _ h1 h2,
    mapClass_blockExchange_left hk hp hq hs rfl rfl rfl, mapClass_arc_outside hk hp hq hs hN,
    mapClass_lowerClass (joinedIn_lowerBlock (lowPoint_mem_lowerBlock hm hi hi')
      (lowPoint_mem_lowerBlock hp le_rfl le_rfl)) (lowerBlock_subset hp (by omega)) fun z hz => ?_,
    lowerClass_trans, lowerClass_trans]
  refine (congrArg Complex.im
    (blockExchange_left hp hq (mem_closedBall_iff_norm.1 hz.1))).trans_le ?_
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hz.2.trans (by norm_num)

/-- Arcs from the right block go to those from the left one, followed by a turn around the other
block. -/
theorem mapClass_arc_right (hm : 1 ≤ m) (hi : s + p ≤ i) (hi' : i + m ≤ s + p + q) (hj : i = j + p)
    (hik : i + m ≤ k) (hjk : j + m ≤ k) {l : ℕ} (hl : l = s + q) (hlk : l + p ≤ k)
    (hx : discMap (isModelHomeo_blockExchange hp hq hs) (lowerIncl k (lowPt hm hik)) =
      lowerIncl k (lowPt hm hjk)) :
    mapClass (discMap (isModelHomeo_blockExchange hp hq hs)) hx (discMap_outer hk _)
      (lowerClass hk _ _) = (lowerClass hk _ _).trans (blockTurn hk hp hlk) := by
  subst hl
  have hN := lowPoint_mem_lowerOutside (k := k) (s := s) (m := p + q) (by omega) (by omega)
  let N : lowerHalf k := ⟨lowPoint k s (p + q), hN.1⟩
  have h1 := discMap_right hp hq hs hq le_rfl le_rfl rfl (by omega) (by omega : s + q ≤ k)
  have h2 := discMap_outside hp hq hs (a := N) hN
  rw [← lowerClass_trans _ (lowPt hq (by omega : s + p + q ≤ k)), ← lowerClass_trans (lowPt hq _) N,
    StableMappingClass.mapClass_trans _ hx h1, StableMappingClass.mapClass_trans _ h1 h2,
    mapClass_blockExchange_right hk hp hq hs rfl rfl rfl _ _ hlk,
    mapClass_arc_outside hk hp hq hs hN,
    mapClass_lowerClass (joinedIn_lowerBlock (lowPoint_mem_lowerBlock hm hi hi')
      (lowPoint_mem_lowerBlock hq le_rfl le_rfl)) (lowerBlock_subset hq (by omega)) fun z hz => ?_]
  · simp only [blockTurn, Path.Homotopic.Quotient.trans_assoc, lowerClass_trans,
      lowerClass_trans_trans]
  refine (congrArg Complex.im
    (blockExchange_right hp hq (mem_closedBall_iff_norm.1 hz.1))).trans_le ?_
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hz.2.trans (by norm_num)

end Action

/-- Disjoint blocks. -/
theorem lowPoint_mem_lowerOutside_of_disjoint {i m n : ℕ} (hm : 1 ≤ m) (hi : i + m ≤ k) (hn : 1 ≤ n)
    (h : s + n ≤ i ∨ i + m ≤ s) : lowPoint k i m ∈ lowerOutside k s n :=
  ⟨lowerBlock_subset hm hi (lowPoint_mem_lowerBlock hm le_rfl le_rfl), not_lt.1 fun h' =>
    disjoint_left.1 (disjoint_closedBall_node_or (k := k) hn hm h) (mem_closedBall_iff_norm.2 h'.le)
      (mem_closedBall_iff_norm.2 (norm_lowPoint_sub hm).le)⟩

/-- **The first hexagon.**  To exchange two blocks with a third one, exchange first the second one
with it, then the first one. -/
theorem modelIsotopic_blockExchange_left {p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hq : 1 ≤ q)
    (hs : s + p + p' + q ≤ k) : ModelIsotopic k (blockExchange k s (p + p') q)
      (blockExchange k s p q * blockExchange k (s + p) p' q) := by
  have hk : 2 ≤ k := by omega
  have hpp : 1 ≤ p + p' := by omega
  have hA : s + (p + p') + q ≤ k := by omega
  have hB : s + p + q ≤ k := by omega
  refine modelIsotopic_of_mapClass hk (isModelHomeo_blockExchange hpp hq hA)
    ((isModelHomeo_blockExchange hp hq hB).mul (isModelHomeo_blockExchange hp' hq hs))
    fun j hj => ?_
  have ho {g} (hg : IsModelHomeo k g) := discMap_outer hk hg
  by_cases h1 : s ≤ j ∧ j + 1 ≤ s + p
  · have hj' : j + q + 1 ≤ k := by omega
    have h2 := lowPoint_mem_lowerOutside_of_disjoint (k := k) (n := p' + q) le_rfl hj (by omega)
      (.inr h1.2)
    have e1 := discMap_left hpp hq hA le_rfl h1.1 (by omega) rfl hj hj'
    have e2 := discMap_outside hp' hq hs (a := lowPt le_rfl hj) h2
    have e3 := discMap_left hp hq hB le_rfl h1.1 h1.2 rfl hj hj'
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_left hk hpp hq hA le_rfl h1.1 (by omega) rfl,
      mapClass_mul _ _ e2 (ho _) e3 (ho _), mapClass_arc_outside hk hp' hq hs h2,
      mapClass_arc_left hk hp hq hB le_rfl h1.1 h1.2 rfl]
  by_cases h2 : s + p ≤ j ∧ j + 1 ≤ s + p + p'
  · have hj' : j + q + 1 ≤ k := by omega
    have h3 := lowPoint_mem_lowerOutside_of_disjoint (k := k) (s := s) (n := p + q) le_rfl hj'
      (by omega) (.inl (by omega))
    have e1 := discMap_left hpp hq hA le_rfl (by omega) (by omega) rfl hj hj'
    have e2 := discMap_left hp' hq hs le_rfl h2.1 h2.2 rfl hj hj'
    have e3 := discMap_outside hp hq hB (a := lowPt le_rfl hj') h3
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_left hk hpp hq hA le_rfl (by omega) (by omega) rfl,
      mapClass_mul _ _ e2 (ho _) e3 (ho _), mapClass_arc_left hk hp' hq hs le_rfl h2.1 h2.2 rfl,
      mapClass_arc_outside hk hp hq hB h3]
  by_cases h3 : s + p + p' ≤ j ∧ j + 1 ≤ s + p + p' + q
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + (p + p') := ⟨j - (p + p'), by omega⟩
    have hi : i + 1 ≤ k := by omega
    have hi' : i + p + 1 ≤ k := by omega
    have h4 := lowPoint_mem_lowerOutside_of_disjoint (k := k) (s := s) (i := s + q + p) (n := p + q)
      hp' (by omega) (by omega) (.inl (by omega))
    have e1 := discMap_right hpp hq hA le_rfl (by omega) (by omega) rfl hj hi
    have e2 := discMap_right hp' hq hs le_rfl (j := i + p) (by omega) (by omega) (by omega) hj hi'
    have e3 := discMap_right hp hq hB le_rfl (by omega) (by omega) rfl hi' hi
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_right hk hpp hq hA le_rfl (by omega) (by omega) rfl hj hi (l := s + q) rfl
        (by omega), mapClass_mul _ _ e2 (ho _) e3 (ho _),
      mapClass_arc_right hk hp' hq hs le_rfl (by omega) (by omega) (by omega) hj hi'
        (l := s + q + p) (by omega) (by omega),
      StableMappingClass.mapClass_trans _ e3 (ho _) (ho _),
      mapClass_arc_right hk hp hq hB le_rfl (by omega) (by omega) rfl hi' hi (l := s + q) rfl
        (by omega), mapClass_blockTurn hk _ hp' _ (by omega) (discMap_outside hp hq hB h4)
          (fun z hz => ?_) (mapClass_arc_outside hk hp hq hB h4 _), blockTurn_add hk hp hp',
      Path.Homotopic.Quotient.trans_assoc]
    rw [sub_self, add_zero]
    exact blockExchange_outside hp hq hp' (.inl (by omega)) (mem_sphere_iff_norm.1 hz).le
  · have h4 {s n : ℕ} (hn : 1 ≤ n) (h : s + n ≤ j ∨ j + 1 ≤ s) :=
      lowPoint_mem_lowerOutside_of_disjoint (k := k) le_rfl hj hn h
    have e1 := discMap_outside hpp hq hA (a := lowPt le_rfl hj) (h4 (by omega) (by omega))
    have e2 := discMap_outside hp' hq hs (a := lowPt le_rfl hj) (h4 (by omega) (by omega))
    have e3 := discMap_outside hp hq hB (a := lowPt le_rfl hj) (h4 (by omega) (by omega))
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_outside hk hpp hq hA (h4 (by omega) (by omega)),
      mapClass_mul _ _ e2 (ho _) e3 (ho _),
      mapClass_arc_outside hk hp' hq hs (h4 (by omega) (by omega)),
      mapClass_arc_outside hk hp hq hB (h4 (by omega) (by omega))]

/-- **The second hexagon.**  To exchange a block with two others, exchange it first with the first
one, then with the second one. -/
theorem modelIsotopic_blockExchange_right {q' : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hs : s + p + q + q' ≤ k) : ModelIsotopic k (blockExchange k s p (q + q'))
      (blockExchange k (s + q) p q' * blockExchange k s p q) := by
  have hk : 2 ≤ k := by omega
  have hqq : 1 ≤ q + q' := by omega
  have hA : s + p + (q + q') ≤ k := by omega
  have hB : s + q + p + q' ≤ k := by omega
  have hC : s + p + q ≤ k := by omega
  refine modelIsotopic_of_mapClass hk (isModelHomeo_blockExchange hp hqq hA)
    ((isModelHomeo_blockExchange hp hq' hB).mul (isModelHomeo_blockExchange hp hq hC))
    fun j hj => ?_
  have ho {g} (hg : IsModelHomeo k g) := discMap_outer hk hg
  have h4 {i m s n : ℕ} (hm : 1 ≤ m) (hi : i + m ≤ k) (hn : 1 ≤ n) (h : s + n ≤ i ∨ i + m ≤ s) :=
    lowPoint_mem_lowerOutside_of_disjoint (k := k) hm hi hn h
  by_cases h1 : s ≤ j ∧ j + 1 ≤ s + p
  · have hj' : j + q + 1 ≤ k := by omega
    have hj'' : j + q + q' + 1 ≤ k := by omega
    have e1 := discMap_left hp hqq hA le_rfl h1.1 h1.2 (by omega) hj hj''
    have e2 := discMap_left hp hq hC le_rfl h1.1 h1.2 rfl hj hj'
    have e3 := discMap_left hp hq' hB le_rfl (by omega) (by omega) rfl hj' hj''
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_left hk hp hqq hA le_rfl h1.1 h1.2 (by omega),
      mapClass_mul _ _ e2 (ho _) e3 (ho _), mapClass_arc_left hk hp hq hC le_rfl h1.1 h1.2 rfl,
      mapClass_arc_left hk hp hq' hB le_rfl (by omega) (by omega) rfl]
  by_cases h2 : s + p ≤ j ∧ j + 1 ≤ s + p + q
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + p := ⟨j - p, by omega⟩
    have hi : i + 1 ≤ k := by omega
    have h5 := h4 (s := s + q) (n := p + q') le_rfl hi (by omega) (.inr (by omega))
    have e1 := discMap_right hp hqq hA le_rfl (by omega) (by omega) rfl hj hi
    have e2 := discMap_right hp hq hC le_rfl h2.1 h2.2 rfl hj hi
    have e3 := discMap_outside hp hq' hB (a := lowPt le_rfl hi) h5
    have e4 := discMap_left hp hq' hB hp le_rfl le_rfl rfl (by omega) (by omega)
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_right hk hp hqq hA le_rfl (by omega) (by omega) rfl hj hi (l := s + q + q')
        (by omega) (by omega), mapClass_mul _ _ e2 (ho _) e3 (ho _),
      mapClass_arc_right hk hp hq hC le_rfl h2.1 h2.2 rfl hj hi (l := s + q) rfl (by omega),
      StableMappingClass.mapClass_trans _ e3 (ho _) (ho _), mapClass_arc_outside hk hp hq' hB h5,
      mapClass_blockTurn hk _ hp _ _ e4 (fun z hz => ?_)
        (mapClass_arc_left hk hp hq' hB hp le_rfl le_rfl rfl _ _ e4)]
    rw [blockExchange_left hp hq' (mem_sphere_iff_norm.1 hz).le]
    simp only [nodeCentre]
    push_cast
    ring
  by_cases h3 : s + p + q ≤ j ∧ j + 1 ≤ s + p + q + q'
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + p := ⟨j - p, by omega⟩
    have hi : i + 1 ≤ k := by omega
    have h5 := h4 (s := s) (n := p + q) le_rfl hj (by omega) (.inl (by omega))
    have e1 := discMap_right hp hqq hA le_rfl (by omega) (by omega) rfl hj hi
    have e2 := discMap_outside hp hq hC (a := lowPt le_rfl hj) h5
    have e3 := discMap_right hp hq' hB le_rfl (by omega) (by omega) rfl hj hi
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_right hk hp hqq hA le_rfl (by omega) (by omega) rfl hj hi (l := s + q + q')
        (by omega) (by omega), mapClass_mul _ _ e2 (ho _) e3 (ho _),
      mapClass_arc_outside hk hp hq hC h5, mapClass_arc_right hk hp hq' hB le_rfl (by omega)
        (by omega) rfl hj hi (l := s + q + q') rfl (by omega)]
  · have e1 := discMap_outside hp hqq hA (a := lowPt le_rfl hj) (h4 le_rfl hj (by omega) (by omega))
    have e2 := discMap_outside hp hq hC (a := lowPt le_rfl hj) (h4 le_rfl hj (by omega) (by omega))
    have e3 := discMap_outside hp hq' hB (a := lowPt le_rfl hj) (h4 le_rfl hj (by omega) (by omega))
    refine ⟨_, e1, (congrArg _ e2).trans e3, ?_⟩
    rw [mapClass_arc_outside hk hp hqq hA (h4 le_rfl hj (by omega) (by omega)),
      mapClass_mul _ _ e2 (ho _) e3 (ho _),
      mapClass_arc_outside hk hp hq hC (h4 le_rfl hj (by omega) (by omega)),
      mapClass_arc_outside hk hp hq' hB (h4 le_rfl hj (by omega) (by omega))]

/-- Isotopies of the model one after the other. -/
theorem modelIsotopic_trans {g'' : ℂ ≃ₜ ℂ} (h : ModelIsotopic k g g')
    (h' : ModelIsotopic k g' g'') : ModelIsotopic k g g'' := by
  rw [ModelIsotopic] at *
  simpa [mul_assoc] using h'.mul_one h

/-- Products of isotopic homeomorphisms of the model. -/
theorem modelIsotopic_mul {f f' : ℂ ≃ₜ ℂ} (hf' : IsModelHomeo k f') (h : ModelIsotopic k g g')
    (h' : ModelIsotopic k f f') : ModelIsotopic k (g * f) (g' * f') := by
  have h1 := (isotopicThrough_conj_modelHomeo hf' h).mul_one h'
  rw [ModelIsotopic]
  simpa [mul_assoc] using h1

/-- The exchange of neighbouring holes at their node is `adjacentTwist`, up to isotopy. -/
theorem modelIsotopic_blockExchange_one (hs : s + 1 < k) :
    ModelIsotopic k (blockExchange k s 1 1) (adjacentTwist k s) := by
  obtain ⟨t, ht, hx⟩ := exists_pair_mem_pieces hs
  exact modelIsotopic_nodeTwist hs ht hx

/-- **A hole is exchanged with its two left neighbours** by two half twists. -/
theorem modelIsotopic_blockExchange_two_one (hs : s + 3 ≤ k) : ModelIsotopic k
    (blockExchange k s 2 1) (adjacentTwist k s * adjacentTwist k (s + 1)) := by
  have h : ModelIsotopic k (blockExchange k s 2 1)
      (blockExchange k s 1 1 * blockExchange k (s + 1) 1 1) :=
    modelIsotopic_blockExchange_left (p := 1) (p' := 1) (q := 1) le_rfl le_rfl le_rfl hs
  exact modelIsotopic_trans h (modelIsotopic_mul (isModelHomeo_adjacentTwist (by omega))
    (modelIsotopic_blockExchange_one (by omega)) (modelIsotopic_blockExchange_one (by omega)))

/-- **A hole is exchanged with its two right neighbours** by two half twists. -/
theorem modelIsotopic_blockExchange_one_two (hs : s + 3 ≤ k) : ModelIsotopic k
    (blockExchange k s 1 2) (adjacentTwist k (s + 1) * adjacentTwist k s) := by
  have h : ModelIsotopic k (blockExchange k s 1 2)
      (blockExchange k (s + 1) 1 1 * blockExchange k s 1 1) :=
    modelIsotopic_blockExchange_right (p := 1) (q := 1) (q' := 1) le_rfl le_rfl le_rfl hs
  exact modelIsotopic_trans h (modelIsotopic_mul (isModelHomeo_adjacentTwist (by omega))
    (modelIsotopic_blockExchange_one (by omega)) (modelIsotopic_blockExchange_one (by omega)))

end AdditionalLemmas.Lego
