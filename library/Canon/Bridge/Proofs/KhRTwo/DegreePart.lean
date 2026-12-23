/-
The part of one degree of a map of labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.CubeEdges
import Canon.Bridge.Proofs.KhRTwo.OutsideEquiv
import Canon.Bridge.Proofs.KhRTwo.SurfaceValues
import Canon.Lemmas.Khovanov.DeformedSigns

/-!
# Parts of maps of labelled states

Khovanov's theory is graded, so the differential and the map of a homogeneous formal map raise the
bidegree by one amount.  A chain map that agrees on homology with such a map may be replaced by its
part there, which still keeps what lies outside a disc.

## Main definitions

* `KhRTwo.shiftPart`: the part of a map that raises the bidegree by a given amount.

## Main results

* `KhRTwo.raises_differential`, `KhRTwo.raises_formalChains`: the differential and formal maps.
* `KhRTwo.eqOnHomology_shiftPart`: the part agrees on homology.
* `KhRTwo.KeepsOutside.shiftPart`: it keeps the outside.
-/

noncomputable section

open Set
open Canon Canon.LinkHomology Canon.BarNatan
open Canon.VirtualTangleDiagram (ofLinkDiagram)

namespace KhRTwo

section Part

variable {U U' V V' : UnorientedDiagram} {s t : ℤ × ℤ}
  {G : (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator V → ℤ)}

/-- The bidegree of a labelled state before the shifts. -/
def bidegree (g : KhovanovGenerator U) : ℤ × ℤ :=
  (g.bracketHeight, g.bracketDegree)

/-- The part of a chain in one bidegree. -/
def part (p : ℤ × ℤ) : (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator U → ℤ) where
  toFun v g := if bidegree g = p then v g else 0
  map_add' v w := funext fun g => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun g => by simp only [Pi.smul_apply]; split_ifs <;> simp

theorem part_apply (p : ℤ × ℤ) (v : KhovanovGenerator U → ℤ) (g : KhovanovGenerator U) :
    part p v g = if bidegree g = p then v g else 0 := rfl

/-- Chains with the same parts in all bidegrees are equal. -/
theorem ext_part {v w : KhovanovGenerator U → ℤ} (h : ∀ p, part p v = part p w) : v = w :=
  funext fun g => by simpa [part_apply] using congrFun (h (bidegree g)) g

/-- The part of a part. -/
theorem part_part (p q : ℤ × ℤ) (v : KhovanovGenerator U → ℤ) :
    part p (part q v) = if p = q then part q v else 0 := by
  funext g
  by_cases h : p = q
  · subst h
    simp only [part_apply, if_true]
    split_ifs <;> rfl
  · rw [if_neg h, part_apply]
    split_ifs with hg
    · rw [part_apply, if_neg fun e => h (hg.symm.trans e)]
      rfl
    · rfl

/-- A map of labelled states raises the bidegree by `s`. -/
def Raises (s : ℤ × ℤ) (G : (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator V → ℤ)) : Prop :=
  ∀ p v, part (p + s) (G v) = G (part p v)

/-- The bidegree rises by `s` when it does so along the entries of the matrix. -/
theorem raises_of_entries (h : ∀ g g', G (Pi.single g 1) g' ≠ 0 → bidegree g' = bidegree g + s) :
    Raises s G := fun p v => by
  classical
  funext g'
  have sum : ∀ v, G v g' = ∑ g, v g * G (Pi.single g 1) g' := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_one (v g), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_one]
  rw [part_apply, sum, sum (part p v)]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h0 : G (Pi.single g 1) g' = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [part_apply, if_pos (add_right_cancel ((h g g' h0).symm.trans hg))]
  · refine (Finset.sum_eq_zero fun g _ => ?_).symm
    by_cases h0 : G (Pi.single g 1) g' = 0
    · rw [h0, mul_zero]
    · rw [part_apply, if_neg fun e => hg ((h g g' h0).trans (by rw [e])), zero_mul]

/-- The part of a map of labelled states that raises the bidegree by `s`. -/
def shiftPart (s : ℤ × ℤ) (G : (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator V → ℤ)) :
    (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator V → ℤ) :=
  LinearMap.pi fun g => LinearMap.proj g ∘ₗ G ∘ₗ part (bidegree g - s)

theorem shiftPart_apply (v : KhovanovGenerator U → ℤ) (g : KhovanovGenerator V) :
    shiftPart s G v g = G (part (bidegree g - s) v) g :=
  rfl

/-- In each bidegree the part of a map is the map. -/
theorem part_shiftPart (p : ℤ × ℤ) (v : KhovanovGenerator U → ℤ) :
    part (p + s) (shiftPart s G v) = part (p + s) (G (part p v)) := by
  funext g
  rw [part_apply, part_apply, shiftPart_apply]
  split_ifs with h
  · rw [h, add_sub_cancel_right]
  · rfl

/-- The part of a map raises the bidegree. -/
theorem raises_shiftPart : Raises s (shiftPart s G) := fun p v => funext fun g => by
  rw [part_shiftPart, part_apply, shiftPart_apply, part_part]
  split_ifs with h h' h'
  · rfl
  · exact absurd (sub_eq_iff_eq_add.2 h) h'
  · exact absurd (sub_eq_iff_eq_add.1 h') h
  · rw [map_zero]
    rfl

/-- What maps of one bidegree do with a map they do with its part. -/
theorem comp_shiftPart {G' : (KhovanovGenerator U' → ℤ) →ₗ[ℤ] (KhovanovGenerator V' → ℤ)}
    {A : (KhovanovGenerator V → ℤ) →ₗ[ℤ] (KhovanovGenerator V' → ℤ)}
    {B : (KhovanovGenerator U → ℤ) →ₗ[ℤ] (KhovanovGenerator U' → ℤ)}
    (hA : Raises t A) (hB : Raises t B) (h : A ∘ₗ G = G' ∘ₗ B) :
    A ∘ₗ shiftPart s G = shiftPart s G' ∘ₗ B := LinearMap.ext fun v => ext_part fun q => by
  obtain ⟨p, rfl⟩ : ∃ p, p + s + t = q := ⟨q - t - s, by abel⟩
  have e := LinearMap.congr_fun h (part p v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at e ⊢
  rw [hA, part_shiftPart, ← hA, e, add_right_comm, part_shiftPart, hB]

end Part

section Differential

open KhovanovB.CubeCommutes

variable {U : UnorientedDiagram}

/-- The degrees of the labels of a state through its circles and those labelled `x`. -/
theorem sum_degree_eq {B : Finset (Fin U.numCrossings)} (l : U.Circle B → KhovanovLabel) :
    ∑ C, (l C).degree = circleExcess (fun _ => True) (U.circleOf B) -
      2 * labelExcess (fun _ => True) (U.circleOf B) (isX l) := by
  have h : (Finset.univ.filter fun _ : MarkedPoint U => True).image (U.circleOf B) =
      Finset.univ := by
    rw [Finset.filter_true_of_mem fun _ _ => trivial]
    exact Finset.image_univ_of_surjective (surjective_circleOf B)
  rw [circleExcess, labelExcess, h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold isX
  cases l C <;> rfl

/-- **The differential of a planar code** raises the height by one and keeps the quantum degree. -/
theorem raises_differential (hU : U.IsPlanar) : Raises (1, 0) (bracketDifferential ℤ U 0 0) := by
  classical
  refine raises_of_entries fun g g' h => ?_
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  rw [bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply, KhovanovGenerator.differentialCoeff] at h
  obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨ha, e⟩, h⟩ := ite_ne_right_iff.1 h
  obtain rfl : B' = insert a B := e
  have hm := mergeOrSplit_circleOf hU ha
  have h := right_ne_zero_of_mul h
  rw [edgeCoeff_eq hm] at h
  have key : ∑ C, (l' C).degree = (∑ C, (l C).degree) - 1 := by
    rw [sum_degree_eq, sum_degree_eq]
    by_cases he : U.circleOf B (.inl (a, 0)) = U.circleOf B (.inl (a, 2))
    · obtain ⟨h₁, h₂⟩ := excess_of_split (fun _ => True) (hm.split he) (fun _ _ _ => Iff.rfl)
        (surjective_circleOf _) h
      rw [h₁, h₂]
      simp
      ring
    · obtain ⟨h₁, h₂⟩ := excess_of_merge (fun _ => True) (hm.merge he) (fun _ _ _ => Iff.rfl)
        (surjective_circleOf _) h
      rw [h₁, h₂]
      simp
      ring
  have hc : ((insert a B).card : ℤ) = B.card + 1 := by
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
  refine Prod.ext hc ?_
  change (∑ C, (l' C).degree) + ((insert a B).card : ℤ) = (∑ C, (l C).degree) + (B.card : ℤ) + 0
  rw [key, hc]
  ring

end Differential

section Formal

variable {S T : Smoothing 0} {x : S.Circle → KhovanovLabel} {y : T.Circle → KhovanovLabel}

/-- The degree of a component with a value other than `0` is the sum of those of its labels. -/
theorem degree_of_componentValue_ne_zero {p : ComponentData (Atom S T)} (hp : p.IsSurface)
    (h : componentValue ℤ (labelWeight x y) p ≠ 0) :
    p.degree - 2 * (p.dots : ℤ) = ∑ a ∈ p.boundary, (2 * (labelWeight x y a : ℤ) - 1) := by
  obtain ⟨-, g, hg⟩ := hp
  have hw : ∀ s : Finset (Fin 0), s.card = 0 := fun s => by rw [s.eq_empty_of_isEmpty]; rfl
  have hc : p.boundaryCircles = p.boundary.card := by
    rw [← p.boundary.card_toLeft_add_card_toRight,
      ← p.boundary.toRight.card_toLeft_add_card_toRight, hw, ComponentData.boundaryCircles,
      p.walls.eq_empty_of_isEmpty, Finset.image_empty]
    rfl
  rw [hw, hc] at hg
  replace h := (ite_ne_right_iff.1 h).1
  rw [ComponentData.genus] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_one]
  zify at h
  omega

/-- **Khovanov's theory is graded**: a cobordism raises the degree of the labels by its own. -/
theorem sum_degree_of_cobordismCoeff_ne_zero {f : Cobordism S T} (h : cobordismCoeff ℤ f x y ≠ 0) :
    ∑ C, (y C).degree = ∑ C, (x C).degree + f.degree := by
  classical
  let w : Atom S T → ℤ := fun a => 2 * (labelWeight x y a : ℤ) - 1
  have hs : ∀ F : Multiset (ComponentData (Atom S T)), (F.map fun p => ∑ a ∈ p.boundary, w a).sum =
      ∑ a, (F.countP (fun p => a ∈ p.boundary) : ℤ) * w a := fun F => by
    induction F using Multiset.induction with
    | empty => simp
    | cons p F ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp [Multiset.countP_cons, add_mul, Finset.sum_add_distrib, add_comm]
  have hd : f.degree = ∑ a, w a := by
    have e : f.degree = (f.components.map fun p => p.degree - 2 * (p.dots : ℤ)).sum := by
      rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Cobordism.degree]
      congr 2
      simp
    rw [e, Multiset.map_congr rfl fun p hp => degree_of_componentValue_ne_zero (f.isSurface p hp)
      fun e => h (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨p, hp, e⟩)), hs]
    simp [f.countP_eq_one]
  have hx : ∀ l : KhovanovLabel, 2 * ((if l = .x then 1 else 0 : ℕ) : ℤ) - 1 = -l.degree := by
    decide
  have hy : ∀ l : KhovanovLabel, 2 * ((if l = .one then 1 else 0 : ℕ) : ℤ) - 1 = l.degree := by
    decide
  rw [hd, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [w, labelWeight, Sum.elim_inl, Sum.elim_inr, hx, hy, Finset.sum_neg_distrib,
    Finset.univ_eq_empty, Finset.sum_empty]
  ring

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {d : ℤ}

/-- The value of a homogeneous entry raises the degree of the labels by its own degree. -/
theorem sum_degree_of_entryValue_ne_zero {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {e : StateHom ℤ hD hD' B B'}
    (he : e ∈ UndottedCob.homDegree ℤ d _ _) {x : D.Circle B → KhovanovLabel}
    {y : D'.Circle B' → KhovanovLabel} (h : entryValue e x y ≠ 0) :
    ∑ C, (y C).degree = ∑ C, (x C).degree + d := by
  by_contra hne
  refine h (Submodule.span_induction (p := fun e _ => entryValue e x y = 0) ?_ (entryValue_zero x y)
    (fun a b _ _ ha hb => ?_)
    (fun c a _ ha => (entryValue_smul c a x y).trans (by rw [ha, mul_zero])) he)
  · rintro _ ⟨f, hf, rfl, rfl⟩
    by_contra h0
    refine hne ?_
    have h1 : cobordismCoeff ℤ f (codeLabels hD B x) (codeLabels hD' B' y) ≠ 0 := fun e => h0 <| by
      change Finsupp.linearCombination ℤ (cobordismMap ℤ) (Finsupp.single f 1) _ _ = _
      rw [Finsupp.linearCombination_single, one_smul, ← e]
      exact congrFun (Matrix.mulVec_single_one _ _) _
    have hs : ∀ {D : LinkDiagram} (hD : (ofLinkDiagram D).IsPlanar) (B)
        (x : D.Circle B → KhovanovLabel), ∑ C, (codeLabels hD B x C).degree = ∑ C, (x C).degree :=
      fun hD B x => Equiv.sum_comp (UnorientedVirtualTangleDiagram.closedCircleEquiv hD B).symm
        fun C => (x C).degree
    have h2 := sum_degree_of_cobordismCoeff_ne_zero h1
    rwa [hs, hs] at h2
  · refine Eq.trans ?_ ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
    change dottedHomMap ℤ _ _ (localToDotted _ _ (a.1 + b.1)) _ _ = _
    rw [map_add, map_add]
    rfl

/-- The shift of the bidegree of the maps that keep the degrees. -/
def shiftBetween (D D' : LinkDiagram) : ℤ × ℤ :=
  (D'.numNegative - D.numNegative,
    D.numPositive - 2 * D.numNegative - (D'.numPositive - 2 * D'.numNegative))

/-- **The map of a formal map that keeps the degrees** has this bidegree. -/
theorem raises_formalChains
    {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (hφ : IsHomogeneousMap ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) φ) :
    Raises (shiftBetween D D') (formalChains ℤ φ) := by
  classical
  refine raises_of_entries fun g g' h => ?_
  have key : ∀ r r' (i : (ofLinkDiagram D).Layer r) (j : (ofLinkDiagram D').Layer r')
      (x : D.Circle (layerState i) → KhovanovLabel) (y : D'.Circle (layerState j) → KhovanovLabel),
      entryValue (chainFamily φ r r' i j) x y ≠ 0 → r' = r ∧ ∑ C, (y C).degree =
        ∑ C, (x C).degree + ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) :=
    fun r r' i j x y h => by
      by_cases hr : r = r'
      · subst hr
        rw [chainFamily, dif_pos rfl, CategoryTheory.eqToHom_refl,
          CategoryTheory.Category.comp_id] at h
        exact ⟨rfl, sum_degree_of_entryValue_ne_zero (hφ r i j) h⟩
      · refine absurd ?_ h
        rw [chainFamily, dif_neg hr]
        exact entryValue_zero x y
  have e : formalChains ℤ φ (Pi.single g 1) g' = familyCoeff (chainFamily φ) g g' :=
    congrFun (Matrix.mulVec_single_one _ _) _
  obtain ⟨hr, hs⟩ := key _ _ _ _ _ _ (right_ne_zero_of_mul fun e' => h (e.trans e'))
  replace hr : (g'.state.card : ℤ) - D'.numNegative = g.state.card - D.numNegative := hr
  replace hs : ∑ C, (g'.label C).degree = ∑ C, (g.label C).degree +
    (D.numPositive - D.numNegative - (D'.numPositive - D'.numNegative)) := hs
  refine Prod.ext (by change (g'.state.card : ℤ) = g.state.card + (_ - _); linarith) ?_
  change (∑ C, (g'.label C).degree) + (g'.state.card : ℤ) =
    (∑ C, (g.label C).degree) + (g.state.card : ℤ) + (_ - _ - (_ - _))
  linarith

end Formal

section Links

variable {D D' : LinkDiagram} {s : ℤ × ℤ} {G H : Chains ℤ D →ₗ[ℤ] Chains ℤ D'}

/-- A map that agrees on homology with one of a single bidegree does so with its part there. -/
theorem eqOnHomology_shiftPart (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : EqOnHomology ℤ G H)
    (hH : Raises s H) : EqOnHomology ℤ (shiftPart s G) H := fun z hz => by
  have hd := raises_differential hD
  have hd' := raises_differential hD'
  have hp : ∀ p, ∃ w, khovanovDifferential ℤ D' w = G (part p z) - H (part p z) := fun p =>
    h _ <| (hd p z).symm.trans ((congrArg _ hz).trans (map_zero _))
  choose w hw using hp
  refine ⟨fun g => w (bidegree g + (1, 0) - s) g, ext_part fun q => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, p + s = q := ⟨q - s, by abel⟩
  obtain ⟨r, hr⟩ : ∃ r, r + (1, 0) = p + s := ⟨p + s - (1, 0), by abel⟩
  have e : part r (fun g => w (bidegree g + (1, 0) - s) g) = part r (w p) := funext fun g => by
    rw [part_apply, part_apply]
    split_ifs with h
    · rw [h, hr, add_sub_cancel_right]
    · rfl
  rw [map_sub, part_shiftPart, hH, ← hr]
  refine (hd' r _).trans ((congrArg _ e).trans ((hd' r _).symm.trans
    ((congrArg _ (hw p)).trans ?_)))
  rw [map_sub, hr, hH, part_part, if_pos rfl]

/-- A dot lowers the quantum degree by two. -/
theorem raises_signedDot (Z : Canon.DrawnDiagram)
    (q : MarkedPoint Z.diagram.toUnorientedDiagram) : Raises (0, -2) (signedDot ℤ Z q) := by
  classical
  refine raises_of_entries fun g g' h => ?_
  rw [signedDot, LinearMap.smul_apply, Pi.smul_apply] at h
  replace h : pointDot ℤ Z.diagram q (Pi.single g 1) g' ≠ 0 := fun e => h (by rw [e, smul_zero])
  rw [pointDot_single] at h
  split_ifs at h with hl
  · obtain rfl : g' = ⟨g.state, Function.update g.label (markedCircle q g.state) .x⟩ := by
      by_contra hne
      exact h (Pi.single_eq_of_ne hne 1)
    have e : (∑ C, ((Function.update g.label (markedCircle q g.state) .x) C).degree) =
        (∑ C, (g.label C).degree) - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (markedCircle q g.state)),
        ← Finset.add_sum_erase _ (fun C => (g.label C).degree)
          (Finset.mem_univ (markedCircle q g.state)), Function.update_self, hl,
        Finset.sum_congr rfl fun C hC => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hC)]]
      change -1 + _ = 1 + _ - 2
      ring
    refine Prod.ext (add_zero _).symm ?_
    change (∑ C, ((Function.update g.label (markedCircle q g.state) .x) C).degree) +
      (g.state.card : ℤ) = (∑ C, (g.label C).degree) + (g.state.card : ℤ) + -2
    rw [e]
    ring
  · exact absurd rfl h

variable {Z W : Canon.DrawnDiagram} {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
  {h : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}

/-- The part of a map that keeps the outside does so. -/
theorem KeepsOutside.shiftPart (hF : KeepsOutside Z W h S F) (s : ℤ × ℤ) :
    KeepsOutside Z W h S (shiftPart s F) where
  state v g' hg' := by
    obtain ⟨g, hg, hst⟩ := hF.state _ _ hg'
    exact ⟨g, fun e => hg (by rw [part_apply, e, ite_self]), hst⟩
  dot y hy q q' hq hq' := comp_shiftPart (raises_signedDot W q') (raises_signedDot Z q)
    (hF.dot y hy q q' hq hq')

/-- A map of this bidegree keeps the degrees. -/
theorem keepsDegrees_of_raises (hF : Raises (shiftBetween Z.diagram W.diagram) F) :
    KeepsDegrees Z W F := fun v g' hv => by
  have e := congrFun (hF (bidegree g' - shiftBetween Z.diagram W.diagram) v) g'
  rw [sub_add_cancel, part_apply, if_pos rfl] at e
  obtain ⟨g, hg⟩ : ∃ g, part (bidegree g' - shiftBetween Z.diagram W.diagram) v g ≠ 0 := by
    by_contra! h0
    exact hv (e.trans (by rw [show part _ v = 0 from funext h0, map_zero]; rfl))
  rw [part_apply] at hg
  obtain ⟨hb, hg⟩ := ite_ne_right_iff.1 hg
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hb
  refine ⟨g, hg, ?_⟩
  simp only [bidegree, shiftBetween, Prod.fst_sub, Prod.snd_sub] at h₁ h₂
  simp only [KhovanovGenerator.homologicalDegree, KhovanovGenerator.quantumDegree]
  constructor <;> linarith

/-- A multiple of a map that keeps the degrees. -/
theorem KeepsDegrees.zsmul (hF : KeepsDegrees Z W F) (c : ℤ) : KeepsDegrees Z W (c • F) :=
  fun v g' hv => hF v g' fun e => hv ((congrArg (c • ·) e).trans (smul_zero c))

/-- A multiple of a map that keeps the outside. -/
theorem KeepsOutside.zsmul (hF : KeepsOutside Z W h S F) (c : ℤ) :
    KeepsOutside Z W h S (c • F) where
  state v g' hv := hF.state v g' fun e => hv ((congrArg (c • ·) e).trans (smul_zero c))
  dot y hy q q' hq hq' := by
    rw [LinearMap.comp_smul, hF.dot y hy q q' hq hq', LinearMap.smul_comp]

end Links

end KhRTwo
